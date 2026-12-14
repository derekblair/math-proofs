from itertools import product
K=list(product((0,1), repeat=5))
def mux_ok(s,x,y,out,b):
 q,sel,neg,l,r=b
 return q==s and sel==s and neg==1-q and l==(neg&x) and r==(sel&y) and out==(l|r)
states=0
for s,x,y,l,r in K:
 actual=0
 for i in range(64):
  b=tuple(i>>j&1 for j in range(6));states+=1024
  if b!=(s,x,y,s,y,x):continue
  actual+=sum(mux_ok(b[0],b[1],b[2],l,j) and mux_ok(b[3],b[4],b[5],r,k) for j in K for k in K)
 expect=int((l,r)==((y,x) if s else (x,y)))
 assert actual==expect and actual%2==expect
print(states,"conceptual full internal assignments; exact counts, including characteristic two, passed")
