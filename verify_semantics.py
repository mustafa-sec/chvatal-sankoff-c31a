"""Compile the mathematical interpretation of the packed witness, then recheck its proof objects."""
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
KERNEL = ROOT / 'kernel'
ENV = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (KERNEL, ROOT / '.lake/build/lib/lean'))))
MODULES = ('MaskLaws Gather Spread Layout Scalar Compare Bellman CertState Encoding Machine '
           'Certified Block Moments Clip Distribution Rate Conclusion Limit Optimality Symmetry Audit').split()

if __name__ == '__main__':
    for name in MODULES:
        subprocess.run(['lean', '-j1', '-o', str(KERNEL / (name + '.olean')), name + '.lean'],
                       cwd=ROOT, env=ENV, check=True)
    for name in MODULES:
        subprocess.run(['leanchecker', '-v', name], cwd=ROOT, env=ENV, check=True)
