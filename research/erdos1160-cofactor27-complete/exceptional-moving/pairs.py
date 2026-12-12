from itertools import product
def mul(x,y):
 a,b,c,d,e,f=x; u,v,w,z,g,h=y
 return tuple(p%3 for p in (a*u+b*w,a*v+b*z,c*u+d*w,c*v+d*z,e+a*g+b*h,f+c*g+d*h))
I=(1,0,0,1,0,0)
def close(A):
 R={I}; todo=[I]
 for x in todo:
  for g in A:
   y=mul(x,g)
   if y not in R:R.add(y);todo.append(y)
 return R
T=(0,1,2,2,0,0)
for v,n,o in [((0,2,1,2,0,1),216,3),((0,1,1,1,1,0),432,8)]:
 assert len(close([T,v]))==n and len(close([T]))==3 and len(close([v]))==o
print("affine generator pairs PASS")
