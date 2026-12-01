from pathlib import Path
def rank_mask(G,M):
 rows=[]
 for i in range(15):
  for d in (1,-1):
   perm=tuple((i+d*j)%15 for j in range(15))
   rows.append((tuple(G[j] for j in perm),tuple(k for k,j in enumerate(perm) if j in M),perm))
 word,mask,perm=min(rows)
 rank=tuple(perm.index(i) for i in range(15))
 return word,mask,rank
if __name__=='__main__':
 G=tuple(map(int,Path('breaks.txt').read_text().splitlines()[10]))
 for M in (frozenset((0,1,2,9,13,14)),frozenset((0,1,2,9,12,13,14))):
  K,L,R=rank_mask(G,M)
  assert G==K and tuple(sorted(M))==L and R==tuple(range(15))
  allread=set()
  for o in range(15):
   for d in (1,-1):
    p=lambda i:(o+d*i)%15
    V=tuple(G[p(i)] for i in range(15))
    X=frozenset(i for i in range(15) if p(i) in M)
    A,B,S=rank_mask(V,X)
    assert (A,B)==(K,L) and S==tuple(R[p(i)] for i in range(15))
    allread.add((V,X))
  assert len(allread)==30
  print('marked rank:',len(M),'blinds; all 30 dihedral gap+mask readings agree, literal stabilizer trivial')
