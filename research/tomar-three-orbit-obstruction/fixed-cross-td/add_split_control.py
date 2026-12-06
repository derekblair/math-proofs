from validate_charts import *
R=list(entries(sys.argv[1],sys.argv[2])); D=entries(sys.argv[1],sys.argv[2])
T=[tuple(map(int,s.split()))for s in Path(sys.argv[1]).read_text().splitlines()]
def transversal(d,U,H,z):
 if d==9:yield z;return
 for i in range(9*d,9*d+9):
  t=T[i];b=1<<t[0];c=1<<t[1];e=1<<t[2]
  if (U&b)|(H&c)|(z[0]&e):continue
  yield from transversal(d+1,U|b,H|c,(z[0]|e,z[1]|1<<i))
C=[m for x,m in transversal(0,0,0,(0,0))]
at=[[r for r in C if r>>i&1]for i in range(81)]
def cover(z):
 if not z:yield frozenset();return
 k=(z&-z).bit_length()-1
 for r in at[k]:
  if z&r==r:
   for L in cover(z^r):yield L|{frozenset(i for i in range(81)if r>>i&1)}
S=list(cover((1<<81)-1));print('split transversals',len(C),'full resolutions',len(S))
ok=lambda U,V:all(len(x&y)<=1 for x,y in product(U,V))
n=0;p=0
for i,j in combinations(range(len(R)),2):
 k,a,U=R[i];l,b,V=R[j]
 if k!=l or not a&b&(15<<9) or (a&b).bit_count()!=1:continue # split line meets both at shared internal role only
 if not (D[R[i]][0]&D[R[j]][0]) or not ok(U,V):continue
 p+=1
 for W in S:
  if ok(U,W) and ok(V,W):
   n+=1; print('concurrent mixed triple',i,j,a,b,D[R[i]][1],D[R[j]][1])
print('compatible common-internal pairs',p,'mixed triples',n)
