"""Exhaust the regenerated witness using Python integers with 32-bit lanes."""
from functools import lru_cache
import mmap
from pathlib import Path

from popcount import popcount

WIDTH = 14
N = 1 << WIDTH
Q = 8192
LANE = 32
ALL = (1 << (LANE*N)) - 1
ONES = ALL // ((1 << LANE) - 1)
GUARD = ONES << (LANE-1)
LOW = tuple(ALL // ((1 << (LANE*(1 << j))) + 1) for j in range(WIDTH))
HIGH = tuple(ALL ^ low for low in LOW)
SIGN = bytes(i ^ 128 for i in range(256))
OFFSET = int.from_bytes(b''.join((4096*popcount(s)).to_bytes(4,'little') for s in range(N)), 'little')

def shifted_profiles(action_sum):
    # Each old profile s uses successor s//2. Only the low half is read.
    raw = action_sum.to_bytes(4*N, 'little')
    out = bytearray(4*N)
    for byte in range(4):
        values = raw[byte:2*N:4]
        out[byte::8] = values
        out[byte+4::8] = values
    return int.from_bytes(out, 'little')

def next_y(action_sum, matches):
    # f0 and f1 index the two possible incoming vertical differences.
    # Process columns backward to gather the action value at the output profile.
    f0 = f1 = action_sum
    for col in reversed(range(WIDTH)):
        stride = LANE << col
        low0 = f0 & LOW[col]
        with_carry = (f1 & LOW[col]) | (low0 << stride)
        if (matches >> col) & 1:
            f0 = (f0 & HIGH[col]) | ((f1 >> stride) & LOW[col])
        f1 = with_carry
    return f0

def verify(path):
    path = Path(path)
    if path.stat().st_size != 2*N*N*2:
        raise ValueError('unexpected witness size')
    with path.open('rb') as src, mmap.mmap(src.fileno(), 0, access=mmap.ACCESS_READ) as data:
        @lru_cache(maxsize=128)
        def row(index):
            raw = data[index*2*N:(index+1)*2*N]
            unsigned = bytearray(4*N)
            unsigned[0::4] = raw[0::2]
            unsigned[1::4] = raw[1::2].translate(SIGN)
            return int.from_bytes(unsigned, 'little') + OFFSET

        def value(x,y):
            if x >= N//2:
                x,y = N-1-x,3-y
            return row(4*x+y)

        failures = tighter_failures = x_choices = 0
        for x in range(N//2):
            for y in range(4):
                move_x = shifted_profiles(value(x//2,y) + value(N//2+x//2,y)) + (2*Q)*(ONES & HIGH[0])
                move_y = next_y(value(x,y//2) + value(x,2+y//2), x if y & 1 else N-1-x)
                target = 2*value(x,y) + 6497*ONES
                # Biased potentials fit in 17 bits. These guarded subtractions
                # cannot borrow from the next lane, even at the tighter target.
                dx,dy = GUARD+move_x-target, GUARD+move_y-target
                failures += N - popcount((dx | dy) & GUARD)
                tighter_failures += N - popcount(((dx-ONES) | (dy-ONES)) & GUARD)
                x_choices += popcount((GUARD+move_x-move_y) & GUARD)
        row.cache_clear()
    if (failures,tighter_failures,x_choices) != (0,39479,445476442):
        raise ValueError((failures,tighter_failures,x_choices))
    print(f'Python exhaustive replay: states={2*N*N} violations={failures} tighter_violations={tighter_failures} X_actions={x_choices}',flush=True)

if __name__ == '__main__':
    verify('results/w14h2.i16')
