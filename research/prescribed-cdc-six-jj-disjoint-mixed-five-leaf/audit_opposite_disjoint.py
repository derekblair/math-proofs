#!/usr/bin/env python3
from verify_v_line_projection import *
S=(0,3,2,1)

def mask(w):
 return w[2]|w[3]<<2|w[4]<<4|w[0]<<6|w[1]<<8
def unmask(z,t):
 w=[z>>6&3,z>>8&3,z&3,z>>2&3,z>>4&3]
 return (*w,2*t^reduce(xor,w))
def transform(z,t,perm):
 w=unmask(z,t);u=[0]*6
 for i,j in enumerate(perm):u[j]=S[w[i]]
 return mask(u)
def place(w,perm):
 u=[0]*6
 for i,j in enumerate(perm):u[j]=w[i]
 return tuple(u)

def main():
 r=random.Random(7838291);wins=[0,0]
 for _ in range(2000):
  P=list(range(6));r.shuffle(P)
  P=[x for x in P if x not in(0,1)]+[x for x in P if x in (0,1)]
  a,c,b,d=(random_profile(r,k,r.randrange(1,6)) for k in (0,1,0,1))
  got=bool(fork(a,{place(q,P) for q in b})&fork(c,{place(q,P) for q in d}))
  hit=False
  for t in range(2):
   pal=S if t else tuple(range(4))
   A={X(x,recol(y,pal)) for x,y in product(a,c)}
   B={X(x,recol(y,pal)) for x,y in product(b,d)}
   fixed={transform(mask(w),t,P) for w in B}
   assert {unmask(z,t) for z in fixed}=={recol(place(w,P),S) for w in B}
   hit|=bool({mask(w) for w in A}&fixed)
  assert got==hit
  wins[hit]+=1
 assert all(wins)
 print('disjoint literal pivot controls [miss,hit]:',wins)
if __name__=='__main__':main()
