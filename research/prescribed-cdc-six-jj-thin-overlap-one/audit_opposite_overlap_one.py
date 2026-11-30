#!/usr/bin/env python3
from verify_v_line_projection import *

S=(0,3,2,1)
def main():
 r=random.Random(83281);wins=[0,0]
 for k in range(1800):
  x,y,z=r.sample(range(N),3)
  a,b,c,d=(random_profile(r,j,r.randrange(1,7)) for j in (x,y,x,z))
  expected=bool(fork(a,b)&fork(c,d))
  rem=[i for i in range(N) if i!=x];r.shuffle(rem)
  ok=False
  for t in range(2):
   pal=S if t else tuple(range(4))
   A={tuple(u[i]^pal[v[i]] for i in rem) for u,v in product(a,c)}
   B={tuple(S[u[i]^pal[v[i]]] for i in rem) for u,v in product(b,d) if u[x]==pal[v[x]]}
   assert all(reduce(xor,w)==2*t for w in A|B)
   ok|=bool({w[:4] for w in A}&{w[:4] for w in B})
  assert expected==ok
  wins[ok]+=1
 assert all(wins)
 print('overlap-one pair-code control [miss,hit]:',wins)
if __name__=='__main__':main()
