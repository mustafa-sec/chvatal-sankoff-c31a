#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p scratch results
python3 - <<'PY'
import pathlib, re
files = sorted(pathlib.Path('.').glob('*.lean'))
for file in files:
    if re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom)\b|^import Mathlib', file.read_text(), re.M):
        raise SystemExit(f'unexpected proof dependency in {file}')
print(f'Proof source scan passed for {len(files)} modules.', flush=True)
PY
lean --version | grep -F 'version 4.36.0'
c++ -O3 -std=c++17 -pthread wide.cpp -o scratch/generate
c++ -O3 -std=c++17 replay.cpp -o scratch/replay
scratch/generate 14 2 100 4 8192 results/w14h2.partial
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
path = Path('results/w14h2.partial')
digest = sha256()
with path.open('rb') as f:
    for chunk in iter(lambda: f.read(4<<20), b''):
        digest.update(chunk)
if path.stat().st_size != 1073741824 or digest.hexdigest() != 'dbc713014f7449a06236fe42c4bf1751e830ea20e7c99c5cdb5a4bcd684c0925':
    raise SystemExit('witness digest or size mismatch')
path.replace('results/w14h2.i16')
print('Regenerated witness matches its published SHA-256.', flush=True)
PY
scratch/replay 14 2 8192 6497 results/w14h2.i16 dense >scratch/replay.txt
cat scratch/replay.txt
grep -Fx 'states=536870912 X_actions=445476442 min=6497 max=6503 required=6497 q=8192 V_min=-12999 V_max=80806 violations=0' scratch/replay.txt
if scratch/replay 14 2 8192 6498 results/w14h2.i16 dense >scratch/negative.txt
then
    echo 'The negative control unexpectedly passed.' >&2
    exit 1
fi
grep -Fx 'states=536870912 X_actions=445476442 min=6497 max=6503 required=6498 q=8192 V_min=-12999 V_max=80806 violations=39479' scratch/negative.txt
python3 verify.py
python3 finite_test.py
sh certify.sh
export LEAN_PATH="$PWD/kernel:$PWD/.lake/build/lib/lean"
lean -j1 Audit.lean >scratch/axioms.txt
cat scratch/axioms.txt
python3 - <<'PY'
from pathlib import Path
import re
text = Path('scratch/axioms.txt').read_text()
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
axioms = {m[1]:set(m[2].split(', ')) for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)}
if not {'Conclusion.binaryChvatalSankoff','exceedsPublishedLedger','Strike.optimum','everyPackedRow'} <= axioms.keys() or any(a-allowed for a in axioms.values()):
    raise SystemExit('axiom audit failed')
print('PASS: numerical certificate, Lean proof replay and axiom audit.')
PY
