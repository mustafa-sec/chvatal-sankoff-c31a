#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p kernel
for target in Witness Bridge Lanes Routing Stripes Packed LCS Episodes Trace packRows kernelProofs groupProofs
do
    lake build "$target"
done
lake env .lake/build/bin/packRows results/w14h2.i16 kernel 0 512
lake env lean --run FastMask.lean
export LEAN_PATH="$PWD/kernel:$PWD/.lake/build/lib/lean"
lean -j1 -o kernel/Fast.olean Fast.lean
python3 check_shards.py --jobs 4 --recheck
python3 cover.py table
lean -j1 -o kernel/Table.olean kernel/Table.lean
python3 check_cover.py
python3 certify_bounds.py
python3 recheck_data.py
python3 verify_semantics.py
lake env leanchecker -v
for module in Witness Bridge LCS Episodes Trace Lanes Routing Stripes Packed
do
    lake env leanchecker -v "$module"
done
lake env leanchecker -v Audit
