"""Prove the finite support and unsigned 17-bit bound of every stored lane."""
from pathlib import Path
import subprocess
import os
from concurrent.futures import ThreadPoolExecutor
import sys
root = Path(__file__).resolve().parent
kernel = root / 'kernel'
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(kernel,root/'.lake/build/lib/lean'))))

def build(m):
    subprocess.run(['lean','-j1','-o',str(kernel/(m+'.olean')),str(kernel/(m+'.lean'))],env=env,check=True)

def tree(start, depth, offset, leaf):
    if depth == 0:
        return leaf(start)
    high = tree(start+2**(depth-1),depth-1,offset,leaf)
    low = tree(start,depth-1,offset,leaf)
    return f'(Well.ite (i.testBit {offset+depth-1}) {high} {low})'

def group(g):
    name = f'Bounds{g}'
    lines = ['import BoundAux','import Table','set_option maxRecDepth 10000','set_option maxHeartbeats 0']
    for j in range(16*g,16*g+16):
        leaf = lambda r: f'(show Well r{r} from rfl)'
        lines.append(f'theorem wellBlock{j} (i : Nat) : Well (block{j} i) := '+tree(64*j,6,0,leaf))
    (kernel/(name+'.lean')).write_text('\n'.join(lines)+'\n')
    build(name)
    print(f'replayed {name}',flush=True)

if __name__=='__main__':
    subprocess.run(['lean','-j1','-o',str(kernel/'BoundAux.olean'),str(root/'BoundAux.lean')],env=env,check=True)
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(group,range(32)))
    lines=['import Table']+[f'import Bounds{i}' for i in range(32)]
    lines+=['set_option maxRecDepth 10000','set_option maxHeartbeats 0',
            'theorem wellTable (i : Nat) : Well (table i) := '+tree(0,9,6,lambda j:f'(wellBlock{j} i)'),
            '#print axioms wellTable']
    (kernel/'TableBounds.lean').write_text('\n'.join(lines)+'\n')
    build('TableBounds')
    for name in ['TableBounds']+[f'Bounds{i}' for i in range(32)]:
        subprocess.run(['leanchecker','-v',name],env=env,check=True)
