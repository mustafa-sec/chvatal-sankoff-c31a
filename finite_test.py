"""Exhaust the stopped-prefix coupling and clipping inequality on small inputs."""
from collections import Counter
from itertools import product
from verify import lcs

coins = (0,1)
def experiment(bits,rx=None,ry=None,orientations=(False,True)):
    # Each block reads exactly three symbols. One orientation starts on each tape.
    xi,yi=iter(rx or ()),iter(ry or ())
    draws=iter(bits)
    xx,yy=[],[]
    bank=0
    for swapped in orientations:
        x,y=[],[]
        def draw(active):
            on_x=active != swapped
            z=next(draws) if rx is None else next(xi if on_x else yi)
            (xx if on_x else yy).append(z)
            (x if active else y).append(z)
            return z
        a,b=draw(True),draw(False)
        draw(a!=b)
        bank+=lcs(x,y)
    return tuple(xx),tuple(yy),bank

def main():
    for orient in product(coins,repeat=2):
        histories=Counter(experiment(bits,orientations=orient) for bits in product(coins,repeat=6))
        on_tapes=Counter()
        for x,y in product(product(coins,repeat=6),repeat=2):
            a,b,score=experiment([],x,y,orient)
            assert len(a)+len(b)==6
            assert score-abs(len(a)-len(b))//2 <= lcs(x[:3],y[:3])
            on_tapes[(a,b,score)]+=1
        assert on_tapes=={k:64*v for k,v in histories.items()}
    for ds in product(range(-3,4),repeat=4):
        sums=[sum(a*(1 if sign else -1) for a,sign in zip(ds,signs))
              for signs in product(coins,repeat=4)]
        assert sum(s*s for s in sums)==16*sum(d*d for d in ds)
        assert sum(abs(s) for s in sums)<=16*2*3
    print('PASS: 4 orientation schedules, 16,384 padded tape pairs, 2,401 exact sign cubes.')
if __name__=='__main__':
    main()
