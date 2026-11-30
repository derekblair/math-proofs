"""Independent labeled ideal recursion with freely insertable suffix vertices."""
from functools import cache
from math import factorial
from pathlib import Path
from subprocess import run

def bits(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length()-1

def count(above, below, impose_01):
    @cache
    def f(S, L):
        if S == 0:
            assert L == 0
            return 1
        ret = sum(f(S, L ^ (1<<i)) for i in bits(L))
        for j in bits(S):
            if impose_01 and j == 1 and S & 1:
                continue
            if any(below[i] & (1<<j) for i in bits(L)):
                continue
            R = S ^ (1<<j)
            released = sum(bool(a&S) and not (a&R) for a in above)
            locked = sum(bool(a&R) for a in above)
            k = R.bit_count() + L.bit_count() + locked
            ways = factorial(k+released)//factorial(k)
            ret += ways * f(R, L)
        return ret
    val = f(31, (1<<len(below))-1)
    return val, f.cache_info().currsize

if __name__ == '__main__':
    t,m = map(int,Path('fixtures39.txt').read_text().split())
    above = tuple(bits(t))
    below = tuple(bits(m))
    # Reverse the poset (including the orientation event) to put the
    # smaller side in the state vector, then complement the pair count.
    total = count(below, above, False)
    reversed_01 = count(below, above, True)
    oriented = total[0]-reversed_01[0]
    raw = run(['./fast','--rows'],input=f'{t} {m}\n',text=True,capture_output=True,check=True)
    assert tuple(map(int,raw.stdout.split())) == (t,m,total[0],oriented)
    print(f'n={5+len(above)+len(below)} masks=({t},{m}) extensions={total[0]} anchor01={oriented} memo={total[1]}/{reversed_01[1]}')
