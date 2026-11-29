from fractions import Fraction as Q
from collections import Counter
def norm(p):
    while p and not p[-1]:p.pop()
    return p
def mul(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):a[i+j]+=x*y
    return norm(a)
def div(p,q):
    r=list(map(Q,p));a=[Q(0)]*max(0,len(r)-len(q)+1)
    while r and len(r)>=len(q):
        k=len(r)-len(q);x=r[-1]/q[-1];a[k]=x
        for i,y in enumerate(q):r[i+k]-=x*y
        norm(r)
    return norm(a),r
def gcd(p,q):
    while q:p,q=q,div(p,q)[1]
    return [x/p[-1] for x in p]
def mp(ls):
    a=[Q(1)]
    for l in ls:
        b=[Q(-1)]+[Q(0)]*(l-1)+[Q(1)]
        a,r=div(mul(a,b),gcd(a,b));assert not r
    return a
def graph(ls,H):
    E=[];n=0
    for k in ls:
        E.extend((n+j,n+(j+1)%k) for j in range(k));n+=k
    A=[(x,y) for u,v in E for x,y in [(u,v),(v,u)]]
    adj={x:[y for z,y in A if z==x] for x in range(n)}
    pos={x:i for i,x in enumerate(A)}
    p=[pos[(v,z)] for u,v in A for z in adj[v] if z!=u]
    assert len(p)==len(A) and len(set(p))==len(p)
    cycles=[];seen=set()
    for j in range(len(p)):
        if j in seen:continue
        q=j;l=0
        while q not in seen:
            seen.add(q);q=p[q];l+=1
        assert q==j;cycles.append(l)
    x=list(range(len(p)));out=[]
    for h in range(1,H+1):
        x=[p[i] for i in x]
        out.append(sum(i==j for i,j in enumerate(x)))
    return n,Counter(map(len,adj.values())),cycles,out
c=0
for g in range(3,21):
    A=graph([g,g,g,2*g,3*g],4*g);B=graph([g,2*g,2*g,3*g],4*g)
    assert A[:2]==B[:2] and mp(A[2])==mp(B[2])
    for h,(a,b) in enumerate(zip(A[3],B[3]),1):
        assert a-b==4*g*(int(h%g==0)-int(h%(2*g)==0));c+=1
    assert A[3][3*g-1]-B[3][3*g-1]==4*g
print('PASS 18 equal-annihilator gadget pairs;',c,'literal exact trace comparisons')
