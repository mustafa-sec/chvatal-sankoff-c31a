"""Build a single quantified Lean theorem from the 32,768 closed row equalities."""
from pathlib import Path
import sys
directory=Path('kernel')
def tree(xs,offset):
    if len(xs)==1:
        return xs[0]
    m=len(xs)//2
    return f'(if i.testBit {offset+m.bit_length()-1} then {tree(xs[m:],offset)} else {tree(xs[:m],offset)})'
def proof(start,depth):
    if not depth:
        return f'(Cover.one (P := passed) (lo := {start}) bellman{start})'
    return f'(Cover.join (lo := {start}) (d := {depth-1}) {proof(start,depth-1)} {proof(start+2**(depth-1),depth-1)})'
def join_groups(start,d):
    if d==6:
        return f'chunk{start//64}'
    return f'(Cover.join (lo := {start}) (d := {d-1}) {join_groups(start,d-1)} {join_groups(start+2**(d-1),d-1)})'
if sys.argv[1]=='table':
    with (directory/'Table.lean').open('w') as f:
        f.write('import Fast\n'+''.join(f'import Rows{j}\n' for j in range(512)))
        f.write('set_option maxRecDepth 100000\n')
        for j in range(512):
            choices=[f'r{64*j+k}' for k in range(64)]
            f.write(f'noncomputable def block{j} (i : Nat) : Nat := '+tree(choices,0)+'\n')
        f.write('noncomputable def table (i : Nat) : Nat := '+tree([f'(block{j} i)' for j in range(512)],6)+'\n')
        f.write('''
def canon (x y : Nat) := if x < 8192 then 4*x+y else 4*(16383-x)+(3-y)
def passed (i : Nat) : Prop :=
  let x := i/4
  let y := i%4
  let eq := if i%2=0 then 16383-x else x
  Fast.check eq (table i) (table (canon (x/2) y)) (table (canon (8192+x/2) y))
    (table (canon x (y/2))) (table (canon x (2+y/2))) = true

def Cover (P : Nat → Prop) (lo d : Nat) := ∀ i, lo ≤ i → i < lo+2^d → P i

theorem Cover.one {P : Nat → Prop} {lo : Nat} (h : P lo) : Cover P lo 0 := by
  intro i h1 h2
  have e : i=lo := by simp at h2; omega
  exact e.symm ▸ h

theorem Cover.join {P : Nat → Prop} {lo d : Nat}
    (left : Cover P lo d) (right : Cover P (lo+2^d) d) : Cover P lo (d+1) := by
  intro i h1 h2
  rw [Nat.pow_succ] at h2
  by_cases h : i < lo+2^d
  · exact left i h1 h
  · exact right i (by omega) (by omega)
''')
elif sys.argv[1]=='proof':
    with (directory/'AllRows.lean').open('w') as f:
        f.write('import Table\n'+''.join(f'import Checked{j}\n' for j in range(512)))
        f.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
        for j in range(512):
            f.write(f'theorem chunk{j} : Cover passed {64*j} 6 := '+proof(64*j,6)+'\n')
        f.write('theorem everyPackedRow (i : Nat) (h : i < 32768) : passed i :=\n')
        f.write('  ('+join_groups(0,15)+') i (Nat.zero_le i) h\n#print axioms everyPackedRow\n')
elif sys.argv[1]=='groups':
    group=16
    for j in range(512//group):
        with (directory/f'Group{j}.lean').open('w') as f:
            f.write('import Table\n'+''.join(f'import Checked{k}\n' for k in range(j*group,(j+1)*group)))
            f.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
            for k in range(j*group,(j+1)*group):
                f.write(f'theorem chunk{k} : Cover passed {64*k} 6 := '+proof(64*k,6)+'\n')
    with (directory/'AllRows.lean').open('w') as f:
        f.write('import Table\n'+''.join(f'import Group{j}\n' for j in range(512//group)))
        f.write('set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
        f.write('theorem everyPackedRow (i : Nat) (h : i < 32768) : passed i :=\n')
        f.write('  ('+join_groups(0,15)+') i (Nat.zero_le i) h\n#print axioms everyPackedRow\n')
