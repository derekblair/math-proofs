from geom import cycles,target,e,compositions
from itertools import permutations,product,combinations
import ctypes
from pathlib import Path
_hit=ctypes.CDLL(str(Path(__file__).resolve().with_name("cycle_fast.so"))).hit_cycle
_hit.argtypes=(ctypes.c_int,ctypes.POINTER(ctypes.c_uint64),ctypes.c_uint64)
_hit.restype=ctypes.c_int

def extend(G,F,M,nf,ms,shared,optional,corner,counts, callback=None):
 n=len(G)
 incidence={e(u,v):[z for z in F if u in F[z] and v in F[z]] for u in range(n) for v in G[u] if u<v}
 if any(len(x)>2 for x in incidence.values()):raise AssertionError
 p,q=shared
 for a,b in permutations(G[corner],2):
  x,y=e(corner,a),e(corner,b)
  if incidence[x]!=[p] or incidence[y]!=[q]:continue
  def allowed(z,x):
   return not target(nf+len(F[z])-2,ms+sum(M>>u&1 for u in F[z])-sum(M>>u&1 for u in x))
  if not allowed(p,x) or not allowed(q,y):continue
  slots=[[None]+[f for f,owners in incidence.items() if owners==[z] and allowed(z,f)] for z in optional]
  for raw in product(*slots):
   sel=[x,y,*(u for u in raw if u is not None)]
   if len(set(sel))!=len(sel):continue
   mult={}
   for edge in sel:
    for u in edge:mult[u]=mult.get(u,0)+1
   if len(mult)>nf or any(k>2 or k==1 and len(G[u])==3 for u,k in mult.items()):continue
   need0=ms-sum(M>>u&1 for u in mult)
   if not 0<=need0<=nf-len(mult):continue
   for tail in permutations(sel[1:]):
    for bits in ((0,*v) for v in product((0,1),repeat=len(sel)-1)):
     path=[a[::(-1 if b else 1)] for a,b in zip([sel[0],*tail],bits)]
     sv=set(sum((list(x) for x in path),[]))
     gaps=[(path[i][1],path[(i+1)%len(path)][0]) for i in range(len(path))]
     if any((v,v) not in gaps for v in sv if sum(v in t for t in path)>1):continue
     nz=[i for i,(u,v) in enumerate(gaps) if u!=v]
     for lens in compositions(nf-len(sel),len(nz)):
      H=[set(row) for row in G];ids=set(sv); boundary={a for a,b in incidence.items() if len(b)==1 and a not in sel}
      for i,l in zip(nz,lens):
       u,v=gaps[i];seq=[u,*range(len(H),len(H)+l-1),v]
       H.extend(set() for j in range(l-1));ids.update(seq)
       for a,b in zip(seq,seq[1:]):
        if b in H[a]:break
        H[a].add(b);H[b].add(a)
       else:continue
       break
      else:
       if len(ids)!=nf or any(len(row)>3 for row in H):continue
       need=ms-sum(M>>v&1 for v in sv)
       new=sorted(ids-set(range(n)))
       if not 0<=need<=len(new):continue
       R={}
       for a,b in boundary:R.setdefault(a,set()).add(b);R.setdefault(b,set()).add(a)
       ends=set(R); bcyc=[]
       while ends:
        comp={min(ends)}; stack=list(comp)
        while stack:
         a=stack.pop()
         for b in R[a]-comp:comp.add(b);stack.append(b)
        ends-=comp
        if all(len(R[a])==2 for a in comp):bcyc.append((sum(1<<a for a in comp),len(comp)))
       A=None
       for marked in combinations(new,need):
        mm=M|sum(1<<v for v in marked)
        counts['extension','tested']+=1
        if any(target(d,(b&mm).bit_count()) for b,d in bcyc):continue
        if A is None:A=(ctypes.c_uint64*len(H))(*(sum(1<<e for e in v) for v in H))
        assert len(H)<64
        if not _hit(len(H),A,mm):
         counts['extension','survive']+=1
         if callback is not None:callback(H,{**F,len(F):ids},mm, sel)

