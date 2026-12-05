"""Exact schedule work counts only, no networking or cryptographic code."""
from itertools import permutations, product

def runs(path):
    return sum(j == 0 or x != path[j-1] for j,x in enumerate(path))

def exact(seq,d):
    n=len(seq)
    best={(0,None):0}
    for t in range(n):
        lo=max(0,t-d); next_lo=max(0,t+1-d)
        new={}
        for (mask,p),cost in best.items():
            for j in range(lo,min(n,t+d+1)):
                bit=1<<(j-lo)
                if mask&bit: continue
                used=mask|bit
                if next_lo>lo and not used&1: continue
                q=used>>(next_lo-lo)
                state=(q,seq[j]); now=cost+(seq[j]!=p)
                new[state]=min(new.get(state,n+1),now)
        best=new
    return min(best.values())

def construct(n):
    p=list(range(n))
    for j in range(2 if n%3==2 else 1,n-1,3):
        p[j],p[j+1]=p[j+1],p[j]
    return p

checks=0
for n in range(1,8):
    ps=list(permutations(range(n)))
    for d in range(4):
        admiss=[p for p in ps if all(abs(t-i)<=d for t,i in enumerate(p))]
        assert admiss
        for seq in product(range(2),repeat=n):
            assert exact(seq,d)==min(runs(tuple(seq[i] for i in p)) for p in admiss)
            checks+=1
print("bounded-shift DP vs independent exhaustive optimum:",checks)
for n in [*range(2,513),8192]:
    p=construct(n)
    seq=tuple(i%2 for i in range(n))
    assert sorted(p)==list(range(n)) and all(abs(t-i)<=1 for t,i in enumerate(p))
    assert runs(tuple(seq[i] for i in p))==(n+4)//3==exact(seq,1)
print("alternating exact construction and DP cases: 512; n=8192 rank-1 optimum 2732")
