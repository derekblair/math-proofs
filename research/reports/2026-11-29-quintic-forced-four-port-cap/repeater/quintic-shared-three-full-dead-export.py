from itertools import combinations,permutations
from functools import cache
from collections import Counter
def run(n):
 f=open("./quintic-shared-three-dead.txt","w")
 P=list(combinations(range(n),2))
 per=list(permutations(range(n)))
 def canon(E):
  return min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in E)) for p in per)
 types={canon([P[j] for j in range(len(P)) if k>>j&1]) for k in range(1<<len(P)) if n*5-2*k.bit_count()<=15}
 C=sorted({tuple(sorted(Counter([a for j in range(10) if k>>j&1 for a in list(combinations(range(5),2))[j]])[i] for i in range(5))) for k in range(1<<10)})
 G=set(C); counts=Counter()
 for E in types:
  A=[set() for _ in range(n)]
  for a,b in E:A[a].add(b);A[b].add(a)
  H=[[0]*n for _ in range(n)]
  for p in per:
   if all(b in A[a] for a,b in zip(p,p[1:])):H[p[0]][p[-1]]+=1
  deficits=[5-len(A[i]) for i in range(n)]
  def dfs(x,ports):
   if x==n:
    ds=tuple(sorted(3-p.bit_count() for p in ports))
    if ds not in G:return
    counts['cross']+=1
    w=[[0]*5 for _ in range(5)]
    for i,j in combinations(range(5),2):
     w[i][j]=w[j][i]=sum(H[a][b] for a in range(n) if ports[i]>>a&1 for b in range(n) if ports[j]>>b&1)
    counts["unit entries"]+=sum(w[i][j]==1 for i,j in combinations(range(5),2))
    if not any(map(any,w)):counts['no live']+=1
    if any(not any(row) for row in w):
     for seam in permutations(range(5)):
      reach=[sum(1<<seam[j] for j,x in enumerate(row) if x) for row in w]
      for k in range(5):
       for i in range(5):
        if reach[i]>>k&1:reach[i]|=reach[k]
      cyc=[i for i in range(5) if reach[i]>>i&1]
      counts["permutation dead pure4" if not cyc else "permutation cyclic pure4"]+=1
      if not cyc:
       P5=list(combinations(range(5),2)); D=[3-p.bit_count() for p in ports]
       for em in range(1<<10):
        dg=[0]*5;ep=[]
        for k,(a,b) in enumerate(P5):
         if em>>k&1:dg[a]+=1;dg[b]+=1;ep.append((a+n,b+n))
        if dg!=D:continue
        ed=list(E)+ep+[(i,j+n) for i in range(n) for j in range(5) if ports[j]>>i&1]
        print(*seam,*[x for e in ed for x in e],file=f)
      if cyc and all(
         not any(reach[i]>>j&1 and not reach[j]>>i&1 for j in cyc) and
         sum(w[i][k] for k in range(5) if reach[seam[k]]>>i&1)==1
         for i in cyc):
       print('PURE4 BOUNDED',E,ports,w,seam);raise SystemExit
    if any(map(any,w)) and all(sum(x>0 for x in row)<=1 and max(row)<=1 for row in w):
     print('MATCHING UNIT',E,ports,w);raise SystemExit
    if any(not any(row) for row in w):counts['isolates']+=1
    else:counts['no isolates']+=1
    return
   for Q in combinations([i for i in range(5) if ports[i].bit_count()<3],deficits[x]):
    p=tuple(sorted((v|(1<<x)) if i in Q else v for i,v in enumerate(ports)))
    if p not in seen[x]:
     seen[x].add(p);dfs(x+1,p)
  seen=[set() for _ in range(n)]
  dfs(0,(0,)*5)
 print(n,len(types),counts)
 f.close()
run(3)
