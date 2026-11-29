def g(u,r):
 return sum(u> (r-u)*2**k for k in range(3))
def blocked(q,n,b,d):
 D=n+q; R=n+2; r=n+3-q; base=max(0,d-1)**2
 W=2*R+q*(n-b-2)
 E=10 if q==0 else n-1
 C=b*r+2 if q==0 else b*(r+2)+1
 shift=2*R+q*(n-2)+b
 if base>W:return True
 L=max(0,D+2*R-d-C//(b-1))
 for u in range(1,R+1):
  for v in range(max(1,L-u),R+1):
   if E*R+3*D*R>shift*R+(b-2)*u*v:continue
   if W*R<2*u*v+R*(base+(D-d)*(g(u,n+3)+g(v,r))):continue
   if q==1:
    rv=R-1
    PX=n-b-2-(v-1).bit_length()
    if PX<0:continue
    if (u-1).bit_length()+(v-1).bit_length()>n-b-2:continue
    if E*rv+3*D*rv>(2*rv+2*b+PX)*rv+(b-2)*(u-1)*v:continue
    if (2*rv+PX)*rv<2*(u-1)*v+rv*(base+(D-d)*(g(u,n+3)+g(v,r))):continue
   return False
 return True
for q in range(2):
 for n in range(13,64):
  for b in range(4,n-1):
   for d in range(n-b):
    assert blocked(q,n,b,d),(q,n,b,d)
print('OK')
