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
for b in range(2,17):
    R.append(multiset([2*x for x in R],b-1)[-1])
def raw_for(k):
    e=k-2
    B=multiset(R,e); A=multiset([0]+R[2:17],e)
    return sum(A[i]*B[e-i] for i in range(e+1))
raw=raw_for(17)
assert raw==23724665731 and raw_for(16)==4485531429
lower=sum(raw_for(k) for k in range(2,16))
assert lower==1051052640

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

want={28:(6064,1466,3538,29261238471),29:(936,244,596,29261247988),
      30:(129,40,98,29261249530),31:(16,6,15,29261249763),
      32:(0,1,2,29261249797)}
for n,d in [(28,11),(29,12),(30,13),(31,14),(32,15)]:
    overlap,duplicates=correction(n,d)
    slots,invalid=slot_correction(17,d)
    tm={}
    for k in (15,16):
        sd,_=slot_correction(k,n-k)
        hi,du=correction(n,n-k)
        tm[k]=(sd,hi,du)
    assert tm[15]==((0,1,2) if n==28 else (0,0,0))
    assert tm[16]=={28:(120,40,98),29:(15,6,15),30:(0,1,2),31:(0,0,0),32:(0,0,0)}[n]
    # At n>=28, all k<=14 have n>=2k and hence no corrections.
    predecessor=lower+raw_for(16)-sum(sum(x) for x in tm.values())
    strict=raw-slots-overlap-duplicates
    result=(slots,overlap,duplicates,strict+predecessor)
    assert result==want[n],(n,result)
    print(n,'uncorrected',raw,'slots',slots,'higher',overlap,'duplicates',duplicates,
          'strict',strict,'predecessor',predecessor,'total',strict+predecessor,flush=True)
    print('  forbidden incoming (e,q) weights', sorted(invalid.items()),flush=True)
print('INDEPENDENT-DEFICIT17-DOWN-TO-N28-SIGNED-ORBITS-PASS')
# Exhaustive centered-left test at n30,31,32 for branch order <=15.
def parts(e,lo=1):
    if not e:
        yield ()
    else:
        for x in range(lo,min(e,14)+1):
            for tail in parts(e-x,x):yield (x+1,)+tail
for d in (12,13,14,15):
    fail=[]
    for e in range(16):
        for w in parts(e):
            if len(w)>d:continue
            total=d+e
            done=0; need=total
            for b in sorted(w,reverse=True):
                need=max(need,done+2*b-2);done+=b
            if need>total:fail.append((e,w))
    assert fail==({12:[(13,(14,)),(14,(15,)),(15,(2,15))],13:[(14,(15,))],14:[],15:[]}[d])
print('INDEPENDENT-DEFICIT17-FINITE-INWARD-CENTERED-QUEUE-PASS')
