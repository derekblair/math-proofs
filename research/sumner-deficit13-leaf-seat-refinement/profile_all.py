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
Att=[Counter(),Counter({1:1})]
Free=[Counter(),Counter({1:1})]
for n in range(2,13):
    dp={(0,0,0):1} # (used order, leaves below root, capped child count)
    for size in range(1,n):
        for leaf,c in Att[size].items():
            out=Counter()
            for (t,l,q),u in dp.items():
                for k in range((n-1-t)//size+1):
                    out[t+k*size,l+k*leaf,min(2,q+k)]+=u*comb(2*c+k-1,k)
            dp=out
    a,f=Counter(),Counter()
    for (t,l,q),v in dp.items():
        if t!=n-1:continue
        a[l]+=v;f[l+(q==1)]+=v
    Att.append(a);Free.append(f)
    assert sum(a.values())==sum(f.values())==R[n]
    if n>=3:assert f[2]==P[n]
    if n>=5:assert f[3]==F[n]
    if n>=4:assert f[n-1]==4+3*(n-2)

def types(inward):
    for b in range(3 if inward else 1,13 if inward else 12):
        old=(11*b-23+6)//7
        reg=P[b]-Q[b]
        if not inward and reg:yield b,0,0,0,reg
        if Q[b]:yield b,1,1,1,Q[b]
        if b>=4:
            for leaf,n in Free[b].items():
                if leaf==2:continue
                if leaf==b-1:
                    yield b,old,min(old,b-2),min(old,b-2),4
                    yield b,old,min(old,b-3),min(old,b-3),3*(b-2)
                    continue
                oldfew=min(old,1) if leaf==3 else old
                bound=min(oldfew,(3*(b+leaf)+1)//2-2-b,3*b-2*leaf-4)
                assert 0<=bound<=oldfew
                yield b,old,oldfew,bound,n
def side(inward):
    G=list(types(inward));modes=[0,1,2];acc=[[0]*(E+1) for _ in modes];tot=[0]*(E+1);jobs=[]
    def visit(i,spend,wt):
        if i==len(G):
            tot[spend]+=wt
            if inward and spend==E and len(jobs)==2:return
            N=sum(x[0] for x in jobs)+(12-len(jobs) if inward else 1)
            for mode in modes:
                left=N
                for b,d0,d1,d2,c in sorted(jobs,key=lambda q:-q[1+mode]):
                    left-=b
                    if left<(d0,d1,d2)[mode]:break
                else:acc[mode][spend]+=wt
            return
        b,x,y,z,v=G[i];j=b-int(inward)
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

few=[a*b for a,b in zip(I[1],reversed(O[1]))]
all=[a*b for a,b in zip(I[2],reversed(O[2]))]
assert sum(old)==2_488_409 and sum(few)-sum(old)==1_112_098
print('full leaf-seat incremental wins:',[b-a for a,b in zip(few,all)])
print('add after few-leaves:',sum(all)-sum(few),'certified combined:',26252416+sum(all),'remaining:',38316397-(26252416+sum(all)))
