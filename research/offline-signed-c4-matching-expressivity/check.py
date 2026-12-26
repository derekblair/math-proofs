from fractions import Fraction as F
from itertools import combinations
from random import Random

def test(q,r,seed):
    rng=Random(seed)
    f=lambda:F(rng.randrange(-4,5),rng.randrange(1,6))
    M=[[f() for j in range(r)] for i in range(q)]
    x=[f() for j in range(r)]
    n=2*(q+r)
    edit=lambda i:(2*i,2*i+1)
    W={edit(q+j):x[j] for j in range(r)}
    for i,j in ((i,j) for i in range(q) for j in range(r)):
        W[2*i,2*(q+j)]=M[i][j]
        W[2*i+1,2*(q+j)+1]=1
    def edge(a,b):return (min(a,b),max(a,b))
    cycles=[]
    for a,b,c,d in combinations(range(n),4):
        for u,v,w in [(b,c,d),(b,d,c),(c,b,d)]:
            cycles.append(tuple(edge(y,z) for y,z in [(a,u),(u,v),(v,w),(w,a)]))
    def total():
        return sum(W.get(a,0)*W.get(b,0)*W.get(c,0)*W.get(d,0) for a,b,c,d in cycles)
    before=total()
    def delta(k,t):
        nonlocal before
        e=edit(k)
        W[e]=W.get(e,0)+t
        after=total()
        ans=after-before
        before=after
        return ans
    queries=0
    for h in range(21):
        if h%3==0 or rng.randrange(4):
            i=rng.randrange(q); a=sum(m*z for m,z in zip(M[i],x))
            assert W.get(edit(i),0)==0 and delta(i,1)==a and delta(i,-1)==-a
            queries+=1
        else:
            j=rng.randrange(r); a=f()
            x[j]+=a
            assert delta(q+j,a)==0
    return queries

count=sum(test(1+i%3,1+(i//3)%3,1700+i) for i in range(36))
print(f"PASS: 36 signed rational rectangular streams, {count} matrix row requests, literal four-cycle deltas")
