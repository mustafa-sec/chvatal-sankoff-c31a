"""Replay the literal definitions independently of their generator."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (ROOT/'kernel', ROOT/'.lake/build/lib/lean'))))

def recheck(name):
    result = subprocess.run(['leanchecker', '-v', name], env=ENV, cwd=ROOT,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError((name, result.returncode, result.stdout))
    return result.stdout.strip()

if __name__ == '__main__':
    with ThreadPoolExecutor(4) as pool:
        for result in pool.map(recheck, (f'Rows{i}' for i in range(512))):
            print(result, flush=True)
    for name in ('Masks', 'Fast', 'Table', 'BoundAux'):
        print(recheck(name), flush=True)
