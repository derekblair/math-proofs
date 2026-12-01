import verify7 as seven
import shape_scan as shape
from score import placements,solve,setup
from maskrank import rank_mask
from collections import Counter
baseG=shape.G;baseM=frozenset(shape.M)
A0,B0=placements(baseG,baseM)
R=rank_mask(baseG,baseM)[2]
F0=[]
assert solve(baseG,baseM,A0|B0,rank=R,on_leaf=F0.append)==(5,122,True)
assert len(F0)==5
assert set(F0)==set(seven.V0)
S=Counter()
for (k,mask),maps in sorted(shape.surv.items()):
 G=shape.W[k];M=frozenset(mask);A,B=placements(G,M)
 T,n,ok=setup(G,M);assert ok
 U=shape.norm(T)
 for shift,sign,L in maps:
  mp=dict(L); assert set(mp)==shape.C and set(mp.values())==set(range(15))-M
  # Exact target equality of allowed rows for every required source
  # constraint, never deduced from matching slots alone.
  assert shape.norm(shape.T,mp.__getitem__)<=U
  move=lambda C:{tuple(sorted((mp[i],v) for i,v in W)) for W in C}
  assert (A,B)==(move(A0),move(B0))
  rank=[-1]*15
  for i,j in L:rank[j]=R[i]
  F=[]
  n,visits,complete=solve(G,M,A|B,rank=rank,on_leaf=F.append)
  assert complete and n==len(F)
  # The source vectors identify the entire retained set; omitted
  # values are intentionally reconstructed as the dummy -1.
  pull=lambda f:tuple(f[mp[i]] if i in mp else -1 for i in range(15))
  assert set(map(pull,F))<=set(F0)
  S.update({'maps':1,'vectors':len(F),'nodes':visits})
  print('verified',k,mask,'source->target',L,'remaining vectors',len(F),
        'ordinary tables',len(T),'matching keys',len(A),len(B-A),'nodes',visits,flush=True)
assert S['maps']==10
print('summary',dict(S),flush=True)
