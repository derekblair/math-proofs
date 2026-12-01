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
    pool=sorted(((w,i) for i,rr in types.items() for r in rr for w in ('+'+r,'-'+r)),key=lambda z:(z[1],z[0]))
    out=set()
    def visit(j,left,parts):
        if left==0:out.add('('+''.join(sorted(parts))+')');return
        for i in range(j,len(pool)):
            w,b=pool[i]
            if b>left:break
            visit(i,left-b,parts+[w])
    visit(0,n-1,[])
    return out
RT={1:{'()'}}
for b in range(2,11):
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

def positive(w):
 depth=0
 for j,c in enumerate(w):
  if c=='(' : depth+=1
  if c==')' : depth-=1
  if c=='-' and depth==1 and w[j+2] != ')': return True
 return False

def add_record(exact,high,tab):
 if not exact or (len(exact)==1 and not high):return
 z=min(exact).encode('ascii')
 c=len(exact);p=sum(map(positive,exact))
 assert c<8 and p<8
 v=64*int(high)+8*c+p
 assert z not in tab or tab[z]==v
 tab[z]=v

def eval_record(a,d,tab):
    exact_= [];high=False
    def word(u,p,flip):
        return '('+''.join(sorted(('+' if s*flip==1 else '-')+word(v,u,flip) for v,s in a[u] if v!=p))+')'
    for p,L in enumerate(a):
        if len(L)<d+1: continue
        for f in (1,-1):
            if not any(len(a[v])==1 and s*f==1 for v,s in L):continue
            di=sum(s*f==-1 for _,s in L)
            if di==d:exact_.append((p,f))
            if di>d:high=True
    if not exact_ or (not high and len(exact_)==1): return
    exact={word(p,-1,f) for p,f in exact_}
    add_record(exact,high,tab)

def flip(word):
 i=0
 def visit():
  nonlocal i
  assert word[i]=='('
  i+=1;P=[]
  while word[i] in '+-':
   c=word[i];i+=1
   P.append(('+' if c=='-' else '-')+visit())
  i+=1;return '('+''.join(sorted(P))+')'
 return visit()
def one_root(n,d,tab):
 slack=n-1-2*d
 if slack<0:return
 assert 3*d+2>=n
 pool=sorted(((sg+r,b-1,b) for b in range(2,slack+2) for r in RT[b] for sg in '+-'),key=lambda z:(z[1],z[0]))
 def go(j,left,chosen,mass,s,t):
  remain=n-1-mass; inward=d-s;outward=remain-inward
  if 1<=inward and 1<=outward and outward+t>=d:
   w='('+''.join(sorted(chosen+['-()']*inward+['+()']*outward))+')'
   if any(len(x)>=3*(d+1) for x in chosen):
    eval_record(graph(w),d,tab)
   elif outward+t>d:
    add_record((w,),True,tab)
   else:
    z=flip(w)
    if z!=w:add_record((w,z),False,tab)
  for k in range(j,len(pool)):
   w,x,b=pool[k]
   if x>left:break
   go(k,left-x,chosen+[w],mass+b,s+(w[0]=='-'),t+(w[0]=='+'))
 go(0,slack,[],0,0,0)
from functools import cache
@cache
def unsigned(k):
 if k==1:return {()}
 P=[(b,t) for b in range(1,k) for t in unsigned(b)]
 out=set()
 def rec(r,j,L):
  if not r:out.add(tuple(sorted(L)));return
  for i in range(j,len(P)):
   b,t=P[i]
   if b>r:break
   rec(r-b,i,L+(t,))
 rec(k-1,0,())
 return out
def rooted_unsigned(A,v,p):
 return tuple(sorted(rooted_unsigned(A,w,v) for w in A[v] if w!=p))
@cache
def skeletons(k):
 skeletons={}
 for t in unsigned(k):
  A=[]
  def add(t,p):
   v=len(A);A.append([p] if p>=0 else [])
   if p>=0:A[p].append(v)
   for s in t:add(s,v)
  add(t,-1)
  key=min(rooted_unsigned(A,v,-1) for v in range(k))
  skeletons[key]=A
 seen=set();out=[]
 for A in skeletons.values():
  for v,w in combinations(range(k),2):
   def root(z,p):
    return (z in (v,w),tuple(sorted(root(y,z) for y in A[z] if y!=p)))
   key=min(root(z,-1) for z in range(k))
   if key in seen:continue
   seen.add(key)
   p=[v,w]+[u for u in range(k) if u not in (v,w)]
   E=tuple((i,j) for i,x in enumerate(p) for j,y in enumerate(p) if i<j and y in A[x])
   out.append((E,tuple(len(A[x]) for x in p)))
 return tuple(out)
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
                    ranges=[]
                    for v,b0 in enumerate(leaves):
                        if v>=2:ranges.append(tuple(range(b0+1)));continue
                        din=sum(z==-1 for u,z in a[v]);dout=len(a[v])-din
                        opts=tuple(i for i in range(b0+1)
                                   if (i+din>=d and b0-i>=1) or (b0-i+dout>=d and i>=1))
                        ranges.append(opts)
                    for split in product(*ranges):
                        exact0=[];high=False
                        for v in range(k):
                            if leaves[v]+len(a[v])<d+1:continue
                            iv=split[v];ov=leaves[v]-iv
                            mn=iv+sum(s<0 for _,s in a[v]);pl=ov+sum(s>0 for _,s in a[v])
                            for f,val,w in ((1,mn,ov),(-1,pl,iv)):
                                if not w or val<d:continue
                                if val==d:exact0.append((v,f))
                                elif val>d:high=True
                        if not exact0 or len(exact0)==1 and not high:continue
                        def encode(v,p,f):
                            inward=split[v] if f==1 else leaves[v]-split[v]
                            P=['-()']*inward+['+()']*(leaves[v]-inward)
                            P.extend(('+' if s*f==1 else '-')+encode(w,v,f) for w,s in a[v] if w!=p)
                            return '('+''.join(sorted(P))+')'
                        exact=frozenset(encode(v,-1,f) for v,f in exact0)
                        add_record(exact,high,tab)
def correction(n,d):
    table={}
    one_root(n,d,table)
    two_roots(n,d,table)
    return (sum((v//8)%8 for v in table.values() if v>=64),
            sum((v//8)%8-1 for v in table.values() if v<64))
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


n=26;d=8
slots,invalid=slot_correction(18,d)
print('slot-ready',slots,flush=True)
tab={}
one_root(n,d,tab);print('single-mark corrections',len(tab),flush=True);two_roots(n,d,tab)
print('actual-multiple-mark table ready',len(tab),flush=True)

higher=sum((v//8)%8 for v in tab.values() if v>=64)
duplicate=sum((v//8)%8-1 for v in tab.values() if v<64)
print('D18 correction',higher,duplicate,'positive',sum(v%8 if v>=64 else max(0,v%8-1) for v in tab.values()),flush=True)
strict=raw-slots-higher-duplicate
strict_by_pos=sum(v%8 if v>=64 else max(0,v%8-1) for v in tab.values())
pos=raw-multiset(R,16)[16]-slots-strict_by_pos
del tab
from collections import Counter
values={}
for k in range(13,18):
    d2=n-k
    r=slot_correction(k,d2)[0];a,b=correction(n,d2)
    values[k]=raw_for(k)-r-a-b
    print('predecessor k',k,'d',d2,'raw slots higher aliases strict',raw_for(k),r,a,b,values[k],flush=True)
n26d14=sum(raw_for(k) for k in range(2,13))+values[13]+values[14]
base=n26d14+sum(values[k] for k in range(15,18))
print('RESULT',n,raw,slots,higher,duplicate,strict,'D14 known',n26d14,'D17 count only',base,'total',strict+base,'strict positive',pos,'strict zero',strict-pos,flush=True)
assert n26d14==200266501

assert (slots,higher,duplicate,strict,base,strict+base,pos,strict-pos)==(
 7343427,1661899,3910763,125835704364,29260854917,155096559281,120227537405,5608166959)
assert values=={13:30950745,14:161950104,15:850785887,16:4485520892,17:23724281637}
