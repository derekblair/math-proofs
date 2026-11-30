from itertools import product
def adj(A,B):
 d,u,m,s,k=A;e,v,n,t,l=B
 for q in range(3):
  # q S endpoints and 2-q M endpoints
  if min(s,t)<q or min(m,n)<2-q:continue
  for f,g in product(range(q+1),repeat=2):
   if f+g>q or not(f<=k<=f+s-q and g<=l<=g+t-q):continue
   z=d+e-2; M=m+n-(2-q); S=s+t-q; K=k+l+q-2*(f+g)
   if not any(z+M+2*S+K<=x<=z+2*M+6*S for x in (4,8,16,32)):return True
 return False


