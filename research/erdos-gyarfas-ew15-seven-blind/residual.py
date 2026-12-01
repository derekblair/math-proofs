from pathlib import Path
from score import placements,solve,TYPES
from orderkey import ring,key,lift_order
from maskrank import rank_mask
from weld_crossing import query
G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[10]))
M=frozenset((0,1,2,9,12,13,14));R=rank_mask(G,M)[2]
A,B=placements(G,M); F=[]
assert solve(G,M,A|B,rank=R,on_leaf=F.append)==(5,122,True)
print('surviving type vectors',len(F),flush=True)
for V in F:
 Q=tuple((x,r,TYPES[f]) for x,r,f in zip(ring(G),G,V) if f!=-1)
 K=key(Q,ring(G))
 res=query(K[0],lift_order(K[1]))
 print(V,res,flush=True)
 if not res[0]:print('key',K,flush=True)
