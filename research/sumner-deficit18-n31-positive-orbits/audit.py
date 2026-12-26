#!/usr/bin/env python3
"""Independent finite polarity+overlap audit; no original JS reused."""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

def convolve(a,b,k):
    out=[0]*(k+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b[:max(0,k+1-i)]):
            out[i+j]+=x*y
    return out
def multiset(T,k):
    F=[1]+[0]*k
    for b,s in enumerate(T[1:],1):
        if not s or b>k: continue
        f=[0]*(k+1)
        for m in range(k//b+1):
            f[b*m]=comb(s+m-1,m)
        F=convolve(F,f,k)
    return F
R=[0,1]
for b in range(2,18):
    R.append(multiset([2*x for x in R],b-1)[-1])
def raw_for(k):
    e=k-2
    B=multiset(R,e); A=multiset([0]+R[2:18],e)
    return sum(A[i]*B[e-i] for i in range(e+1))
raw=raw_for(18)
assert raw==125848620453 and raw_for(17)==23724665731
lower=sum(raw_for(k) for k in range(2,18))
assert lower==29261249800

def comps(t,k):
    if not k:
        if not t:yield ()
        return
    for x in range(t+1):
        for r in comps(t-x,k-1): yield (x,)+r

def rooted_types(n, types):
    pool=sorted((w,i) for i,rr in types.items() for r in rr for w in ('+'+r,'-'+r))
    out=set()
    def visit(j,left,parts):
        if left==0:out.add('('+''.join(parts)+')');return
        for i in range(j,len(pool)):
            w,b=pool[i]
            if b<=left:visit(i,left-b,parts+[w])
    visit(0,n-1,[])
    return out
RT={1:{'()'}}
for b in range(2,7):
    RT[b]=rooted_types(b,RT)
    assert len(RT[b])==R[b]

def graph(word):
    a=[]; i=0
    def add(parent,s):
        nonlocal i
        assert word[i]=='('
        i+=1;v=len(a);a.append([])
        if parent>=0:a[v].append((parent,-s));a[parent].append((v,s))
        while word[i] in '+-':
            s=1 if word[i]=='+' else -1
            i+=1;add(v,s)
        assert word[i]==')'
        i+=1
    add(-1,0);assert i==len(word)
    return a

def eval_record(a,d,tab):
    exact=set();high=False
    def word(u,p,flip):
        return '('+''.join(sorted(('+' if s*flip==1 else '-')+word(v,u,flip) for v,s in a[u] if v!=p))+')'
    for p,L in enumerate(a):
        if len(L)<d+1: continue
        for f in (1,-1):
            if not any(len(a[v])==1 and s*f==1 for v,s in L):continue
            di=sum(s*f==-1 for _,s in L)
            if di==d:exact.add(word(p,-1,f))
            if di>d:high=True
    if not exact or (not high and len(exact)==1): return
    key=min(exact)
    info=(frozenset(exact),high)
    assert key not in tab or info==tab[key]
    tab[key]=info

def one_root(n,d,tab):
    slack=n-1-2*d
    if slack<0:return
    pool=sorted((sg+r,b-1,b) for b in range(2,slack+2) for r in RT[b] for sg in '+-')
    def go(j,left,chosen,mass):
        remain=n-1-mass
        for inbound in range(remain+1):
            w='('+''.join(sorted(chosen+['-()']*inbound+['+()']*(remain-inbound)))+')'
            eval_record(graph(w),d,tab)
        for k in range(j,len(pool)):
            w,x,b=pool[k]
            if x<=left:
                go(k,left-x,chosen+[w],mass+b)
    go(0,slack,[],0)

def skeletons(k):
    """Quotient direct connected edge-subsets by the two-tag unsigned unrooted code."""
    seen=set()
    edges=list(combinations(range(k),2))
    for E in combinations(edges,k-1):
        adj=[[] for _ in range(k)]
        for x,y in E:adj[x].append(y);adj[y].append(x)
        reached={0}
        while True:
            bigger=reached.union(v for w in reached for v in adj[w])
            if bigger==reached:break
            reached=bigger
        if len(reached)!=k:continue
        def root(u,p):
            return ('H' if u<2 else 'I')+'('+''.join(sorted(root(v,u) for v in adj[u] if v!=p))+')'
        key=min(root(u,-1) for u in range(k))
        if key not in seen:
            seen.add(key)
            yield E,tuple(map(len,adj))

def two_roots(n,d,tab):
    extra=n-2-2*d
    for k in range(2,3+extra):
        res=extra-(k-2)
        if res<0:continue
        base=[d,d]+[1]*(k-2)
        for E,used in skeletons(k):
            for r in comps(res,k):
                leaves=[base[i]+r[i]+1-used[i] for i in range(k)]
                if min(leaves)<0:continue
                for signs in product((1,-1),repeat=k-1):
                    a=[[] for _ in range(k)]
                    for (x,y),s in zip(E,signs):
                        a[x].append((y,s));a[y].append((x,-s))
                    for split in product(*(range(b+1) for b in leaves)):
                        b=[L[:] for L in a]
                        for i,v in enumerate(leaves):
                            for j in range(v):
                                s=-1 if j<split[i] else 1; index=len(b)
                                b[i].append((index,s));b.append([(i,-s)])
                        assert len(b)==n
                        eval_record(b,d,tab)
def correction(n,d):
    table={}
    one_root(n,d,table)
    two_roots(n,d,table)
    return (sum(len(w) for w,high in table.values() if high),
            sum(len(w)-1 for w,high in table.values() if not high))
def slot_correction(k,d):
    E=k-2
    out=multiset(R,E)
    states={(0,0):1}
    for excess in range(1,E+1):
        updated={}
        nb=R[excess+1]
        for (e,q),c in states.items():
            for r in range((E-e)//excess+1):
                key=(e+excess*r,q+r)
                updated[key]=updated.get(key,0)+c*comb(nb+r-1,r)
        states=updated
    assert sum(w*out[E-e] for (e,q),w in states.items())==raw_for(k)
    invalid={}
    for (e,q),w in states.items():
        if q>d and w:
            invalid[e,q]=w*out[E-e]
    return sum(invalid.values()),invalid


n=31;d=13
slots,invalid=slot_correction(18,d)
higher,duplicate=correction(n,d)
prior=lower-sum(correction(n,14))-slot_correction(17,14)[0]
assert prior==29261249763
strict=raw-slots-higher-duplicate
print(n,raw,slots,higher,duplicate,strict,prior,strict+prior,invalid)
tab={}
one_root(n,d,tab);two_roots(n,d,tab)
def stats(w):
 a=graph(w)
 def dfs(v,p):return 1+sum(dfs(z,v) for z,s in a[v] if z!=p)
 inn=tuple(sorted(dfs(v,0) for v,s in a[0] if s==-1 and len(a[v])>1))
 out=tuple(sorted(dfs(v,0) for v,s in a[0] if s==1 and len(a[v])>1))
 return (sum(b-1 for b in inn),inn,out)
from collections import Counter
O=Counter();P=Counter()
for ws,hi in tab.values():
 stats0=tuple(sorted(stats(w) for w in ws))
 if hi:O[stats0]+=1
 else:P[stats0]+=1
print('higher',list(sorted(O.items())))
print('dups',list(sorted(P.items())))
strict_by_pos=sum(sum(s[0]>0 for s in SS)*c for SS,c in O.items())+sum(max(0,sum(s[0]>0 for s in SS)-1)*c for SS,c in P.items())
print('positive corrections',strict_by_pos,'positive',raw-multiset(R,16)[16]-slots-strict_by_pos)

print('strict zero',strict-(raw-multiset(R,16)[16]-slots-strict_by_pos))

assert (slots,higher,duplicate,strict,strict+prior)==(1009,244,596,125848618604,155109868367)
assert invalid=={(14,14):45,(15,14):98,(15,15):16,(16,14):728,(16,15):105,(16,16):17}
assert correction(n,14)==(6,15) and slot_correction(17,14)[0]==16
higher_positive=sum(sum(s[0]>0 for s in SS)*c for SS,c in O.items())
duplicates_positive=sum(max(0,sum(s[0]>0 for s in SS)-1)*c for SS,c in P.items())
assert (higher_positive,duplicates_positive)==(179,343)
assert strict_by_pos==522 and raw-multiset(R,16)[16]-slots-strict_by_pos==120239320980
assert strict-120239320980==5609297624
def parts(e,i=1):
 if not e:
  yield ()
 else:
  for k in range(i,e+1):
   for tail in parts(e-k,k):yield (k+1,)+tail
tested=0;failed=[]
for e in range(1,17):
 for w in parts(e):
  if len(w)>13:continue
  tested+=1
  if 17 in w:failed.append((e,w));continue
  used=0
  for b in w[::-1]:
   u=31 if b==16 else 2*b-2
   if used+u>13+e:
    failed.append((e,w));break
   used+=b
assert tested==907 and failed==[(14,(15,)),(15,(16,)),(16,(2,16)),(16,(17,))]
print('positive size partitions',tested,'pre-repair overloads',failed)
def lows(Q,m,k=16):return (Q*m-comb(Q,2))//(m-k)
assert lows(54,27)<=2*(27-26)
for m in (28,29,30):
 assert lows(56,m)<=2*(m-25)
for m in (29,30):
 assert lows(58,m)<=2*(m-27)
for l,t,U in [(5,4,24),(6,5,22),(7,6,21)]:
 for Q in (58,59):
  for m in range(29,3*(17+l)//2-2):
   k=15 if Q==58 else 16
   assert lows(Q,m,k)<=2*(m-U+1-t),(l,Q,m)
for m in range(29,41):
 assert (m-16)*(2*m-50)-(58*m-comb(58,2))==2*(m-35)**2+3
assert 58-1-40>16 and 59-1-40>17
print('D18-N31-POSITIVE-INWARD-AND-SIGNED-ORBIT-PASS')
