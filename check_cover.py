"""Assemble and independently check the universal row theorem."""
import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=3)
    ap.add_argument('--resume', action='store_true')
    args = ap.parse_args()
    root = Path(__file__).resolve().parent
    directory = root / 'kernel'
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (directory, root / '.lake/build/lib/lean'))))

    def run(cmd):
        return subprocess.check_output(cmd, env=env, cwd=root, stderr=subprocess.STDOUT, text=True)

    run([sys.executable, 'cover.py', 'groups'])

    def check(i):
        name = f'Group{i}'
        if not (args.resume and (directory / (name + '.olean')).is_file()):
            run([str(root / '.lake/build/bin/groupProofs'), str(directory), str(i)])
        return run(['leanchecker', '-v', name]).strip()

    with ThreadPoolExecutor(args.jobs) as pool:
        for result in pool.map(check, range(32)):
            print(result, flush=True)
    print(run(['lean', '-j1', '-o', str(directory / 'AllRows.olean'), str(directory / 'AllRows.lean')]).strip(), flush=True)
    print(run(['leanchecker', '-v', 'AllRows']).strip(), flush=True)


if __name__ == '__main__':
    main()
