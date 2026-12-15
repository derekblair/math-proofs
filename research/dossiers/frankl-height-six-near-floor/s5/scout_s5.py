from math import isqrt

def g(u,r):return sum(u>(r-u)*2**i for i in range(4))
for q in (0,1):
 bad=[]
 for n in range(13,66):
  D=n+q;R=n+3;rx=n+4;ry=rx-q
  for b in range(3,n-1):
   for d in range(min(n-b-1,isqrt(3*n+4-b)+1)+1):
    base=max(0,d-1)**2
    for u in range(1,R+1):
     for v in range(1,R+1):
      W=2*R+q*(n-b-2)
      C=b*(n+4+q)+2-q
      if (b-1)*(D+2*R-d-u-v)>C:continue
      w=base+(D-d)*(g(u,rx)+g(v,ry))
      if W*R<2*u*v+w*R:continue
      P=n-b-2-(v-1).bit_length()
      if P<(u-1).bit_length():continue
      S=R-1
      if q==0:
       if 2*S*S<2*(u-1)*(v-1)+w*S:continue
      else:
       if (2*S+P)*S<2*(u-1)*v+w*S:continue
      possible=False
      for o in range(n-b-1):
       for h in (b-1,b):
        m=o+h
        if m<5 or sum(__import__('math').comb(m,i) for i in range(3,m+1))<D:continue
        E=D-4+(m+2)//3
        if (3*D+E)*R>(2*R+q*m+h)*R+(b-2)*u*v:continue
        if (2*R+q*o)*R < 2*u*v+R*(base+o+(D-d-1)*(g(u,rx)+g(v,ry))):continue
        if q==0:
         if (3*D+E)*S>(2*S+2*h)*S+(b-2)*(u-1)*(v-1):continue
        else:
         if (3*D+E)*S>(2*S+2*h+min(P,o))*S+(b-2)*(u-1)*v:continue
        possible=True
      if possible:bad.append((n,b,d,u,v))
 print(q,len(bad),bad[:60],flush=True)
 assert not bad, (q,bad[:60])
