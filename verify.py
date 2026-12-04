"""Check scalar transitions and exhaust the certificate using Python integers.
The default uses sampled scalar states and a full packed replay. Use --full
to visit every state with the slower scalar implementation instead.
"""
import argparse
import itertools
import mmap
import random
import struct
from pathlib import Path

from popcount import popcount


def bits(word, width):
    return [(word >> col) & 1 for col in range(width)]


def update(columns, profile, letter):
    old = [0, *itertools.accumulate(profile)]
    new = [0]
    for j, col in enumerate(columns, 1):
        new.append(max(old[j], new[-1], old[j-1] + (letter == col)))
    return sum((b-a) << i for i, (a, b) in enumerate(zip(new, new[1:])))


def lcs(x, y):
    row = [0] * (len(x) + 1)
    for letter in y:
        prev = row
        row = [0]
        for i, col in enumerate(x):
            row.append(max(row[-1], prev[i+1], prev[i] + (col == letter)))
    return row[-1]


def check_transitions():
    checked = 0
    for w in range(1, 7):
        n = 2**w
        for x, s, b in itertools.product(range(n), range(n), range(2)):
            scalar = update(bits(x, w), bits(s, w), b)
            z = s | (x if b else n-1-x)
            assert scalar == z & ~(z-(2*s+1))
            checked += 1
    # All short action/draw histories, checking the bank against actual prefixes.
    def walk(window, queue, s, bank, xs, ys, depth):
        assert bank <= lcs(xs, ys)
        for j in range(len(window)+1):
            assert bank + popcount(s % (1 << j)) <= lcs(xs+window[:j], ys)
        if not depth:
            return
        for bit in (0, 1):
            walk(window[1:]+[bit],queue,s>>1,bank+(s&1),xs+window[:1],ys,depth-1)
            walk(window,queue[1:]+[bit],update(window,bits(s,len(window)),queue[0]),
                 bank,xs,ys+queue[:1],depth-1)
    for x, y in itertools.product(range(8), range(2)):
        walk(bits(x,3),[y],0,0,[],[],5)
    return checked


def verify(path, w, h, q, lower, samples):
    n, k = 2**w, 2**h
    size = n*n*k//2
    rng = random.Random(3101)
    indices = range(size) if samples is None else sorted(set(
        [0,size-1,*rng.sample(range(size), min(size,samples))]))
    assert path.stat().st_size == 2*size
    with path.open('rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as data:
        def value(x,y,s):
            if x >= n//2:
                x, y = n-1-x, k-1-y
            off = 2*((x*k+y)*n+s)
            return struct.unpack_from('<h',data,off)[0]+q*popcount(s)//2
        low, high = None,None
        for index in indices:
            row, s = divmod(index,n)
            x,y = divmod(row,k)
            ns = update(bits(x,w),bits(s,w),y&1)
            a = sum(value((x>>1)+(bit*n//2),y,s>>1) for bit in (0,1))+2*q*(s&1)
            b = sum(value(x,(y>>1)+(bit*k//2),ns) for bit in (0,1))
            gain = max(a,b)-2*value(x,y,s)
            if gain < lower:
                raise ValueError((x,y,s,gain,lower))
            low = gain if low is None else min(low,gain)
            high = gain if high is None else max(high,gain)
    print(f'Python certificate replay: states={len(indices)} min={low} max={high}')


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--full',action='store_true')
    ap.add_argument('--samples',type=int,default=100000)
    ap.add_argument('--table',type=Path,default=Path('results/w14h2.i16'))
    args=ap.parse_args()
    print('scalar vs bit-vector transitions:',check_transitions())
    verify(args.table,14,2,8192,6497,None if args.full else args.samples)
    if not args.full:
        import replay_packed
        replay_packed.verify(args.table)
