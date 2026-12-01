from itertools import permutations,product,combinations
from geom import cycles,target,e
from collections import Counter

def expand(T,E,G,F,ms,counts):
 if T[0]!=(6,3):return
 n=len(G)
 bs=[frozenset(F[a]&F[b]) for a,b in E]
 incidence={e(u,v):[z for z in range(4) if u in F[z] and v in F[z]] for u in range(n) for v in G[u] if u<v}
 # A primal edge between two vertices on a facial cycle could be a chord
 # unless the patch explicitly tracks individual face edges. Use F alone only
 # as a permissive over-cover of possible boundary edge ownership.
 for flank in (2,3):
  U=F[1]&F[flank]
  if (sum(ms>>u&1 for u in U)!=2):continue
  y,=U-(F[0]&F[1])
  for a in G[y]-U:
   for b in G[y]-U-{a}:
    if a not in F[1] or b not in F[flank]:continue
    if len(incidence[e(a,y)])!=1 or len(incidence[e(b,y)])!=1:continue
    k=5-flank
    slots=[[None]+[p for p,owners in incidence.items() if owners==[x]] for x in (0,k)]
    for raw in product(*slots):
     sel=[e(a,y),e(b,y),*(p for p in raw if p is not None)]
     if len(set(sel))!=len(sel):continue
     for tail in permutations(sel[1:]):
      for bits in product((0,1),repeat=len(sel)):
       path=[p[::(-1 if bit else 1)] for p,bit in zip([sel[0],*tail],bits)]
       sev=set(sum((list(x) for x in path),[]))
       gaps=[(path[i][1],path[(i+1)%len(path)][0]) for i in range(len(path))]
       shared=[v for v in sev if sum(v in p for p in path)>1]
       if any((v,v) not in gaps for v in shared):continue
       nz=[i for i,(x,z) in enumerate(gaps) if x!=z]
       from geom import compositions
       for gap_lengths in compositions(6-len(sel),len(nz)):
        gr=[set(row) for row in G]
        ids=set(sev)
        for i,l in zip(nz,gap_lengths):
         x,z=gaps[i]
         seq=[x,*range(len(gr),len(gr)+l-1),z]
         gr.extend(set() for j in range(l-1))
         ids.update(seq)
         for u,v in zip(seq,seq[1:]):
          if v in gr[u]: break
          gr[u].add(v);gr[v].add(u)
         else:continue
         break
        else:
         if len(ids)!=6 or any(len(row)>3 for row in gr):continue
         new=sorted(ids-set(range(n)))
         cy=cycles(gr)
         for m in (3,4):
          for mark in combinations(new,m-sum(ms>>v&1 for v in sev)) if 0<=m-sum(ms>>v&1 for v in sev)<=len(new) else ():
           M=ms|sum(1<<v for v in mark)
           counts['extension',m,'tested']+=1
           if not any(target(d,(b&M).bit_count()) for b,d in cy):
            counts['extension',m,'survive']+=1
