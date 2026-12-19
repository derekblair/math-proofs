from fractions import Fraction
P=(4,8,16,32)
def hit(d,m,s,k):
 return any(d+m+2*s+k<=q<=d+2*m+6*s for q in P)
X=sorted([(11,3,5),(12,3,4),(12,2,4),(13,2,3),(14,1,2)])
assert all(hit(d,d-s,s,k) for d,a,b in X for s in range(a,b+1) for k in range(s+1))
G=lambda d,dirty:(d-int(dirty))//2
def residual(d,dirty):
 g=G(d,dirty)
 return max(0,11*(d+g)-13*(5*(d-6)-g))
A=[residual(d,True) for d in range(3,9)]
assert A==[252,198,168,114,84,30]
assert all(residual(d,f)==0 for d in (9,10,11) for f in (0,1))
pal=[]
for d in range(3,9):
 for u in range(1,d+1):
  if Fraction(A[d-3],u)<=84:continue
  for s in range(d-u+1):
   if d==3 and s==0:continue
   m=d-u-s
   for k in range(s+1):
    if not hit(d,m,s,k):pal.append((d,u,m,s,k))
assert pal==[(3,1,0,2,2),(4,1,2,1,1),(5,1,4,0,0),(5,1,0,4,4),(6,1,2,3,3)]
assert 252+2*84==420 and 420//3==140 and 390//3==130
assert Fraction(280-130,11)<14 and Fraction(140,11)<14
print("clean union arithmetic, dirty residuals and expensive types:", A,pal)
