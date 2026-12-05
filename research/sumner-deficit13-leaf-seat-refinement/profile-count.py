from math import comb, ceil
from collections import Counter
from itertools import permutations
from functools import lru_cache

E=11
def euler(r,n):
    f=[1]
    for i in range(1,n+1):
        v=sum(f[i-j]*sum(k*r[k] for k in range(1,j+1) if j%k==0) for j in range(1,i+1))
        q,t=divmod(v,i)
        assert t==0
        f.append(q)
    return f
R=[0,1]
for b in range(2,13):R.append(euler([2*r for r in R],b-1)[-1])

def spider_shapes(b):
    return [(i,j,b-1-i-j) for i in range(1,b) for j in range(i,b)
            if b-1-i-j>=j]

def burnside_three(b):
    n=0
    for L in spider_shapes(b):
        tot=G=0
        for p in permutations(range(3)):
            if any(L[p[i]]!=L[i] for i in range(3)):continue
            G+=1;k=0;used=set()
            for i in range(3):
                if i in used:continue
                k+=L[i];j=i
                while j not in used:
                    used.add(j);j=p[j]
            tot+=(1+sum(L[i] for i in range(3) if i==p[i]))*(1<<k)
        val,rem=divmod(tot,G)
        assert rem==0
        n+=val
    return n

def literal_three(b):
    count=0
    for L in spider_shapes(b):
        edges=[]
        for q in L:
            p=0
            for _ in range(q):
                v=len(edges)+1;edges.append((p,v));p=v
        all_keys=set()
        for word in range(1<<(b-1)):
            adj=[[] for _ in range(b)]
            for i,(x,y) in enumerate(edges):
                sign=(word>>i)&1
                adj[x].append((y,sign));adj[y].append((x,1-sign))
            def code(v,p):
                return '('+''.join(sorted(str(t)+code(w,v) for w,t in adj[v] if w!=p))+')'
            all_keys.update(code(v,-1) for v in range(b))
        count+=len(all_keys)
    return count

P=[0]+[(b*(1<<(b-1))+(1<<((b-1)//2) if b%2 else 0))//2 for b in range(1,13)]
Q=[0]+[b+1 if b in (3,5,7) else 0 for b in range(1,13)]
F=[0]+[burnside_three(b) if b>=5 else 0 for b in range(1,13)]
assert all(F[b]==literal_three(b) for b in range(5,13))
def types(inward):
    for b in range(3 if inward else 1,13 if inward else 12):
        old=(11*b-23+6)//7
        reg=P[b]-Q[b]
        volume=[]
        if not inward and reg:volume.append((b,0,0,reg))
        if Q[b]:volume.append((b,1,1,Q[b]))
        if b>=4:
            assert b>=5 or F[b]==0
            volume.extend([(b,old,min(old,b-2),4),(b,old,min(old,b-3),3*(b-2))])
        if F[b]:volume.append((b,old,min(old,1),F[b]))
        other=R[b]-P[b]-F[b]-(4+3*(b-2) if b>=4 else 0)
        assert other>=0
        if other:volume.append((b,old,old,other))
        yield from volume

def side(inward):
    G=list(types(inward));modes=[0,1];acc=[[0]*(E+1) for _ in modes];tot=[0]*(E+1);jobs=[]
    def visit(i,spend,wt):
        if i==len(G):
            tot[spend]+=wt
            if inward and spend==E and len(jobs)==2:return
            N=sum(x[0] for x in jobs)+(12-len(jobs) if inward else 1)
            for mode in modes:
                left=N
                for b,d0,d1,c in sorted(jobs,key=lambda q:-q[1+mode]):
                    left-=b
                    if left<(d0,d1)[mode]:break
                else:acc[mode][spend]+=wt
            return
        b,x,y,v=G[i];j=b-int(inward)
        for k in range((E-spend)//j+1):
            if k:jobs.append(G[i])
            visit(i+1,spend+k*j,wt*comb(v+k-1,k))
        del jobs[len(jobs)-(E-spend)//j:]
    visit(0,0,1)
    return acc,tot

I,It=side(True);O,Ot=side(False)
assert It==euler([0,0]+[R[b]-P[b]+Q[b] for b in range(3,13)],E)
assert Ot==euler(R,E)
old=[a*b for a,b in zip(I[0],reversed(O[0]))]
new=[a*b for a,b in zip(I[1],reversed(O[1]))]
assert old==[65488,0,32360,22230,63990,110550,186745,326076,582800,260718,510224,327228]
print('rooted 3-leaf oriented (non-star) counts:',F)
print('new centered wins:',[b-a for a,b in zip(old,new)])
print('new disjoint:',sum(new)-sum(old),'certified combined:',26252416+sum(new),'remaining:',38316397-(26252416+sum(new)))
