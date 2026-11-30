import sys
from itertools import combinations
from functools import lru_cache
pairs=list(combinations(range(6),2))
degrees=[sum(1<<i for i,e in enumerate(pairs) if t in e)for t in range(6)]
cuts=[sum(1<<i for i,(a,b) in enumerate(pairs) if (m>>a^m>>b)&1)for m in range(64)]
@lru_cache(None)
def partition(R):
    if not R: return ((),)
    x=R&-R
    rest=R^x
    p=rest
    out=[]
    while True:
        out.extend((p|x,*q)for q in partition(rest^p))
        if not p: break
        p=(p-1)&rest
    return tuple(out)
part=[partition(63^(1<<t))for t in range(6)]
assert all(len(ps)==52 for ps in part)
mx=[[0,0,0]for _ in range(11)]
for H in range(1<<15):
    m=H.bit_count()
    if not 2<=m<=10: continue
    score=[max(0,3-(H&c).bit_count())for c in cuts]
    charges=[max(sum(score[s]for s in p)for p in ps)for ps in part]
    B=min(70,sum(max(4-(H&d).bit_count(),c)for d,c in zip(degrees,charges)))
    s=2*m-3
    n=2*(2*m-2+9*s+6*(B//4)+2*B)+2
    if sys.argv[1:]==['--rows']: print(H,m,B,n)
    row=mx[m]
    row[0]+=1
    if n>row[1]:row[1:]=[n,B]
for m in range(2,11):
    count,n,B=mx[m]
    print(m,count,B,n)
