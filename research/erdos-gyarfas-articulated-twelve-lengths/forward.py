from itertools import combinations,product
from concurrent.futures import ProcessPoolExecutor
from cover_forward import catalog,search
from sys import argv
def D(x):return x>=4 and x&(x-1)==0
def domain():
  def hit(S,j,k):
   q={0}
   for _ in range(k):q={x+y for x in q for y in S}
   return any(D(x+j) for x in q)
  def good(S):return S[0]>=2 and all(hit(S,j,1) for j in range(3)) and hit(S,1,2) and all(hit(S,j,3) for j in range(4))
  R=set()
  for a,d in [(x,1) for x in range(2,9)]+[(6,5),(1,5),(8,11),(2,5)]:
   V=tuple(a+d*j for j in range(7))
   for size in (5,6,7):
    R.update(x for x in combinations(V,size) if good(x))
  return sorted(R)
def run(S):
 L=S[-1];C=catalog(S)
 return S,len(C),sum(bool(x.chain) for x in C),search(S,gap_sets=(tuple(range(L)),))
if __name__=='__main__':
 U=domain()
 assert len(U)==58
 with ProcessPoolExecutor(max_workers=int(argv[1]) if len(argv)>1 else 3) as e:
  results=list(e.map(run,U))
 for S,n,q,r in results:
  print(S,n,q,r)
 assert all(not r[0] for _,_,_,r in results)
 print('TOTAL:',len(results),sum(q for _,_,q,_ in results),sum(r[1] for _,_,_,r in results))
