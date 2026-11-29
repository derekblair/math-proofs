from itertools import combinations,product
from random import Random
from subprocess import run
R=Random(892)
A=['160']; rows=[]
for z in range(160):
 n=R.randint(1,10);d=[R.randint(1,4) for _ in range(n)]
 P={(i,j):{(a,b) for a in range(d[i]) for b in range(d[j]) if R.random()<.65} for i,j in combinations(range(n),2)}
 A.extend((str(n),' '.join(map(str,d))))
 for i,j in combinations(range(n),2):
  row=sorted(P[i,j]);A.append(str(len(row))+' '+' '.join(str(x) for q in row for x in q))
 result=[]
 for m in range(1<<n):
  H=[i for i in range(n) if m>>i&1]
  # no arc consistency or colored pruning, just literal assignments
  for v in product(*(range(d[i]) for i in H)):
   if all((v[a],v[b]) in P[i,j] for (a,i),(b,j) in combinations(enumerate(H),2)):
    result.append(m);break
 rows.append(result)
p=run(['./signature-dfs-audit'],input='\n'.join(A)+'\n',capture_output=True,text=True,check=True)
for a,b in zip(rows,p.stdout.splitlines(),strict=True):
 assert a==list(map(int,b.split()))
print('literal independent CSP versus ascending root-first DFS',len(rows),'inputs',sum(map(len,rows)),'candidate masks')
