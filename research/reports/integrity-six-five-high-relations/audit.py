"""Literal ideal recursion independent of the chamber polynomial."""
from functools import cache
from pathlib import Path
from subprocess import Popen, PIPE, run
from itertools import combinations
import sys

RELATIONS={'s13': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)), 's14': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3)), 's15': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (4, 2)), 's16': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 2), (4, 2)), 's17': ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (4, 2), (4, 3)), 's18': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3)), 's19': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 3), (4, 3)), 's20': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (4, 2), (4, 3)), 's21': ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (4, 1), (4, 2), (4, 3)), 's22': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)), 's23': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (4, 3)), 's24': ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4))}


def bits(s):
    while s:
        b=s&-s
        s^=b
        yield b.bit_length()-1

def middle_types(shape):
    n=range(5); rel=set(RELATIONS[shape])
    subsets=[frozenset(bits(s)) for s in range(1,32)]
    def down(t): return all(y not in t or x in t for x,y in rel)
    def up(t): return all(x not in t or y in t for x,y in rel)
    return [(A,B) for A in subsets if down(A)
            for B in subsets if up(B) and all((a,b) in rel for a in A for b in B)]

def predecessors(shape, A, B, mid):
    U,L=list(bits(A)),list(bits(B))
    ms=middle_types(shape)
    pred=[0]*(5+len(U)+len(L)+mid.bit_count())
    for x,y in RELATIONS[shape]: pred[y]|=1<<x
    for i,w in enumerate(U,5): pred[i]=w
    for i,w in enumerate(L,5+len(U)):
        for j in bits(w): pred[j]|=1<<i
    for i,t in enumerate(bits(mid),5+len(U)+len(L)):
        down,up=ms[t]
        pred[i]=sum(1<<a for a in down)
        for b in up: pred[b]|=1<<i
    return pred

def orders(p, extra=None):
    p=list(p)
    if extra:
        a,b=extra
        p[b]|=1<<a
    @cache
    def count(S):
        if not S: return 1
        return sum(count(S^(1<<i)) for i in bits(S) if not p[i]&S)
    out=count((1<<len(p))-1)
    count.cache_clear()
    return out

def check_unresolved(sh):
    total=0
    for log in sorted(Path('.').glob(f'unresolved-{sh}-*.txt')):
        for line in log.read_text().splitlines():
            A,B,m=map(int,line.split())
            p=predecessors(sh,A,B,m)
            Z=orders(p); assert Z>0
            for a,b in combinations(range(len(p)),2):
                x=orders(p,(a,b))
                if Z<=3*x<=2*Z:
                    print(sh,A,B,m,len(p),Z,a,b,x)
                    total+=1
                    break
            else: raise AssertionError((sh,A,B,m,Z))
    print(sh,total,"exact outside-pair witness rows")

def check_panel(sh):
    fixtures={}
    for m in range(1<<len(middle_types(sh))):
        for r,k in [(0,0),(0,4),(0,8),(1,3),(1,8)]:
            with Popen(['./generator',sh,str(k),str(m),str(r),'emit'],stdout=PIPE,
                       stderr=PIPE,text=True) as p:
                first=prev=None
                target=None
                for line in p.stdout:
                    row=tuple(map(int,line.split()))
                    if first is None:
                        first=row
                    prev=row
                    if target is None or (row[0].bit_count()+row[1].bit_count() >
                                          target[0].bit_count()+target[1].bit_count()):
                        target=row
                assert p.wait()==0
                for row in [first,prev,target]:
                    if row: fixtures[row]=None
    r=run(['./evaluate',sh,'--rows'],input=''.join('%d %d %d\n'%k for k in fixtures),
          text=True,capture_output=True,check=True)
    seen=set()
    for line in r.stdout.splitlines():
        A,B,m,Z,orr=map(int,line.split())
        p=predecessors(sh,A,B,m)
        assert orders(p)==Z and orders(p,(0,4))==orr,(sh,A,B,m,Z,orr)
        seen.add((A,B,m))
        print(sh,len(p),A,B,m,Z,orr)
    assert seen==set(fixtures)
    print(sh,len(fixtures),'independent ideal totals and orientations matched')

if __name__=='__main__':
    for sh in ([sys.argv[2]] if len(sys.argv)>2 else RELATIONS):
        if len(sys.argv)>1 and sys.argv[1]=='unresolved':
            check_unresolved(sh)
        else:
            check_panel(sh)
