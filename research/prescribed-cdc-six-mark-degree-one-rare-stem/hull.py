from itertools import product,combinations_with_replacement
from functools import cache
import sys
L=int(sys.argv[1]) if len(sys.argv)>1 else 128
CUT=4
def join(d,e):
 return tuple(min(CUT,d[k]+e[k],1+d[k^1]+e[k^1]) for k in (0,1))
def hull(S):
 P=sorted(set(S))
 def cross(o,a,b):return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
 def side(P):
  r=[]
  for x in P:
   while len(r)>1 and cross(r[-2],r[-1],x)<=0:r.pop()
   r.append(x)
  return r
 if len(P)<=1:return tuple(P)
 return tuple(side(P)[:-1]+side(P[::-1])[:-1])
@cache
def prod(X,Y):
 A=[]
 for (a,b),(u,v) in product(X,Y):
  s=b*v;t=a*v+b*u
  A.extend(product((s//L,-((-s)//L)),(t//(2*L),-((-t)//(2*L)))))
 return hull(A)
Q={(0,1):((L,L),),(1,0):((L,-L),)}
while True:
 R={d:list(q) for d,q in Q.items()}
 for (d,x),(e,y) in combinations_with_replacement(list(Q.items()),2):
  k=join(d,e)
  R.setdefault(k,[]).extend(prod(x,y))
 R={d:hull(q) for d,q in R.items()}
 if R==Q:break
 Q=R
if __name__ == '__main__':
 for d,q in sorted(Q.items()):
  print(*d,len(q),*(k for xy in q for k in xy))
