from geom import cycles,target,e,compositions
from itertools import permutations,product,combinations

def extend(G,F,M,nf,ms,shared,optional,corner,counts, callback=None):
 n=len(G)
 incidence={e(u,v):[z for z in F if u in F[z] and v in F[z]] for u in range(n) for v in G[u] if u<v}
 if any(len(x)>2 for x in incidence.values()):raise AssertionError
 p,q=shared
 for a,b in permutations(G[corner],2):
  x,y=e(corner,a),e(corner,b)
  if incidence[x]!=[p] or incidence[y]!=[q]:continue
  slots=[[None]+[f for f,owners in incidence.items() if owners==[z]] for z in optional]
  for raw in product(*slots):
   sel=[x,y,*(u for u in raw if u is not None)]
   if len(set(sel))!=len(sel):continue
   if len(set(sum((list(z) for z in sel),[])))>nf:continue
   if any(target(nf+len(F[incidence[z][0]])-2,ms+sum(M>>u&1 for u in F[incidence[z][0]])-sum(M>>u&1 for u in z)) for z in sel):continue
   for tail in permutations(sel[1:]):
    for bits in ((0,*v) for v in product((0,1),repeat=len(sel)-1)):
     path=[a[::(-1 if b else 1)] for a,b in zip([sel[0],*tail],bits)]
     sv=set(sum((list(x) for x in path),[]))
     gaps=[(path[i][1],path[(i+1)%len(path)][0]) for i in range(len(path))]
     if any((v,v) not in gaps for v in sv if sum(v in t for t in path)>1):continue
     nz=[i for i,(u,v) in enumerate(gaps) if u!=v]
     for lens in compositions(nf-len(sel),len(nz)):
      H=[set(row) for row in G];ids=set(sv)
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
       C=cycles(H)
       for marked in combinations(new,need):
        mm=M|sum(1<<v for v in marked)
        counts['extension','tested']+=1
        if not any(target(d,(b&mm).bit_count()) for b,d in C):
         counts['extension','survive']+=1
         if callback is not None:callback(H,{**F,len(F):ids},mm, sel)

