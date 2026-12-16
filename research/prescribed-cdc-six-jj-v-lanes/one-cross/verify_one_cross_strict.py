#!/usr/bin/env python3
from verify_v_line_projection import *
def anchors(r,x,n):
 a=[]
 for _ in range(n):
  q=[r.randrange(2) if i!=x else 0 for i in range(N)]
  q[(x+1)%N]^=reduce(xor,q)
  a.append(tuple(q))
 return a

def main():
 r=random.Random(11288);hit=0
 for _ in range(1000):
  x,y,z=r.sample(range(N),3)
  a,b=anchors(r,x,r.randrange(1,3)),anchors(r,y,r.randrange(1,3))
  l,R=random_profile(r,y,r.randrange(1,5)),random_profile(r,x,r.randrange(1,5))
  f=set().union(*(old_a_line(x,c) for c in a))
  g=set().union(*(old_a_line(y,c) for c in b))
  result=bool(fork(f,l)&fork(g,R))
  c={(X(u,tuple((v&1)^(v>>1) for v in w))) for u,w in product(a,l)}
  d={(X(u,tuple((v&1)^(v>>1) for v in w))) for u,w in product(b,R)}
  cross=any((q[x]>>1)==(v[x]^(w[x]>>1)^(w[x]&1)) and u[y]==(w[y]>>1) for q,v,w,u in product(l,b,R,a))
  assert result==(bool(c&d) or cross)
  hit+=result
 print('one cross strict exact iff',hit,1000-hit)
if __name__=='__main__':main()
