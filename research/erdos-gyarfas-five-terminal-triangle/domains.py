from itertools import combinations
from peel_spectra import D,bounds
from cap5 import cap,matrices
from gap_union5 import cut

def candidates():
 R=set()
 def add(W):
    S=tuple(sorted({w+d for w in W for d in (2,3)}))
    assert len(S)==5
    if not bounds(S):return
    if any(s+2 in D for s in S):return
    if not any(s in D for s in S) or not any(s+1 in D for s in S):return
    if not any(x+y+1 in D for x,y in combinations(S,2)):return
    R.add(S)
 for a in range(1,522):add(range(a,a+4))
 for a in range(1,524):
  for c in range(1,525):
    if c>a+2 or c<a-1:add((a,a+1,c))
 return sorted(R,key=lambda S:(S[-1],S))

if __name__=='__main__':
 R=candidates()
 A=[S for S in R if S[-1]+1<=cap(S)]
 C=[S for S in A if S[-1]+1<=cut(S)]
 print(len(R),len(A),len(C),file=__import__('sys').stderr)
 print('five',[(S,matrices(tuple(sorted(S[-1]-x for x in S)),5)) for S in C if matrices(tuple(sorted(S[-1]-x for x in S)),5)],file=__import__('sys').stderr)
 for S in C:print(*S)
