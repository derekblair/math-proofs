#!/usr/bin/env python3
from collections import Counter
from itertools import combinations
from importlib.machinery import SourceFileLoader
from pathlib import Path
import ast,json,sys
A0=SourceFileLoader('point','hall-heart20-control.py').load_module()
P=Path(sys.argv[1]); roster=Path(sys.argv[2]); cert=Path(sys.argv[3])
small_roster={(int(l),int(j)):z for l,j,z in (x.split('\t',2) for x in P.read_text().splitlines())} if P.is_file() else None
C=[0,1,2,4,6,8,10,12,14,16,18,21,22,24,26,28,31,32,34,36]
def checked_cap(A,V):
    n=len(V)
    if n<3:return n
    adj={v:[s for u,s in A[v].items() if u in V] for v in V}
    l=sum(len(z)==1 for z in adj.values())
    val=min(C[n],3*(n+l)//2-3)
    if l==2:
        exceptional=n in (3,5,7) and all(len(z)!=2 or z[0]==z[-1] for z in adj.values())
        val=min(val,n+int(exceptional))
    if l==3 and n>=5:val=min(val,n+1)
    return val
def can_allocate(need,free):
    tasks=[u for u in need for _ in range(max(0,need[u]))]
    partners=[None]*len(free)
    by={u:[k for k,E in enumerate(free) if u in E] for u in need}
    def augment(i,seen):
       for k in by[tasks[i]]:
          if k in seen:continue
          seen.add(k)
          if partners[k] is None or augment(partners[k],seen):
             partners[k]=i;return True
       return False
    return all(augment(i,set()) for i,t in enumerate(tasks))
def no_deficit(A,H,types,B):
    Ext=20-len(H)
    for q in range(1,1<<len(types)):
      wanted={}
      D=0
      for j,(u,s,t) in enumerate(types):
        if not q>>j&1:continue
        if u in wanted:
          wanted=None;break # choose both signs at a parent => whole exterior
        wanted[u]=s;D+=t
      if wanted is None:continue
      assert 0<D<=Ext
      need={u:max(0,B[u,s]-D+1) for u,s in wanted.items()}
      free=[]
      for u,v in combinations(H,2):
       ku,kv=wanted.get(u,0),wanted.get(v,0)
       if not ku and not kv:continue
       if v in A[u]:
         if A[u][v]==ku:need[u]-=1
         if A[v][u]==kv:need[v]-=1
       elif ku and ku==kv:free.append((u,v))
       else:
         if ku:need[u]-=1
         if kv:need[v]-=1
      if can_allocate(need,free):return False
    return True
R={(r['leaf'],r['global_shape'],r['m']) for r in map(json.loads,roster.read_text().splitlines())}
F={}; seen=set(); tally=Counter()
for msg in cert.read_text().splitlines():
    if msg.startswith('TOTAL'):continue
    a,b,c,data=msg.split(maxsplit=3);l,j,m=map(int,(a,b,c))
    assert (l,j,m) in R and (l,j,m) not in seen
    seen.add((l,j,m)); result=ast.literal_eval(data)
    if result is None:tally[False]+=1;continue
    if isinstance(result[0],str):
        assert result[0]=='empty'
        if small_roster is None:
            if l not in F:F[l]=(P/f'SK{l}.txt').read_text().splitlines()
            shape=F[l][j]
        else:shape=small_roster[l,j]
        assert not A0.spectrum(A0.tree(shape,m))
        tally[True]+=1;continue
    assert result[0] in (-1,0,1),result
    sign,d,V,g=result;V=set(V)
    if small_roster is None:
        if l not in F:F[l]=(P/f'SK{l}.txt').read_text().splitlines()
        shape=F[l][j]
    else:shape=small_roster[l,j]
    A=A0.tree(shape,m);H=[u for u in range(20) if len(A[u])>1]
    assert V<=set(H) and len(V)>=2 and sum(v in V for u in V for v in A[u])==2*(len(V)-1)
    score=A0.spectrum(A); assert score
    if sign==0:
        assert d==0 and g==38 and V==set(H)
    else:
        D=sorted(score if sign<0 else {37-x for x in score})
        low=[x for x in D if x<d];high=[x for x in D if x>=d]
        assert low and high and min(high)==d
        assert max(low)<max(high) and 38*max(low)<703
        assert 38*max(low)+(g-1)*(max(high)-max(low))<703
        assert 38*max(low)+g*(max(high)-max(low))>=703
    assert checked_cap(A,V)<=g
    B={(u,s):max(min(score) if s<0 else 37-max(score),d if u in V and s==sign else 0)
       for u in H for s in (-1,1)}
    parents={}; after=set(H)-V
    def adj_min(u,p):
        tasks={}
        for v in A[u]:
            if v in after:
                after.remove(v);parents[v]=u
                sub=adj_min(v,u)
                tasks[v]=min([B[u,A[u][v]]]+list(sub.values()))
                tasks.update(sub)
        return tasks
    maps={}
    for root in sorted(V):maps.update(adj_min(root,-1))
    assert not after
    for k,val in enumerate(sorted(maps.values()),len(V)):assert k<=val
    types=[]
    for u in H:
        for s in [-1,1]:
            t=sum(z==s and len(A[v])==1 for v,z in A[u].items())
            if t:types.append((u,s,t))
    assert no_deficit(A,H,types,B), (l,j,m,V)
    tally[True]+=1
assert seen==R
print('independent matching replay',dict(tally),'all',len(seen),'PASS')
