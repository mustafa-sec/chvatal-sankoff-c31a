from pathlib import Path
def keys(i):
    x,y=divmod(i,4)
    def key(x,y):
        if x >= 8192:
            x,y = 16383-x,3-y
        return x*4+y
    return [i,key(x//2,y),key(x//2+8192,y),key(x,y//2),key(x,y//2+2)]
def row(i):
    x,y=divmod(i,4)
    a=' '.join('r'+str(k) for k in keys(i))
    e=x if y&1 else 16383-x
    return f'theorem bellman{i} : Fast.check {e} {a} = true := rfl'
def source(idx, count=64):
    ids=range(64*idx,64*idx+count)
    modules=sorted(set(k//64 for i in ids for k in keys(i)))
    return ('import Fast\n'+''.join(f'import Rows{m}\n' for m in modules)+
            'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n' +
            '\n'.join(row(i) for i in ids)+'\n')
if __name__=='__main__':
    for idx in range(512):
        Path(f'kernel/Checked{idx}.lean').write_text(source(idx))
