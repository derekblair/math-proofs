#!/usr/bin/env python3
from verify_v_line_projection import *
S=(0,3,2,1)
def pairs(a,c,k,t):
 h=tuple(range(4)) if t==0 else S
 return {tuple(x^h[y] for i,(x,y) in enumerate(zip(u,v)) if i!=k) for u,v in product(a,c) if u[k]==h[v[k]]}

def main():
 r=random.Random(532)
 winners=[0,0]
 for i in range(1300):
  x,y=r.sample(range(6),2)
  Z=[random_profile(r,j,r.randrange(1,7)) for j in (x,y,x,y)]
  w0,w1,w2,w3=Z
  expected=bool(fork(w0,w1)&fork(w2,w3))
  active=[k for k in range(6) if k not in (x,y)]
  perm=active[:];r.shuffle(perm)
  out=[]
  for t in range(2):
   left,right=pairs(w0,w2,y,t),pairs(w1,w3,x,t)
   # In respective 5-tuples the omitted coordinate stays zero: remove it independently.
   left={tuple(z[i-(y<i)] for i in active) for z in left}
   right={tuple(z[i-(x<i)] for i in active) for z in right}
   l={w[:3] for w in left};rr={recol(w[:3],S) for w in right}
   assert all(reduce(xor,w)==2*t for w in left|right)
   def permute(a):
    w=(*a,(2*t)^reduce(xor,a))
    return tuple(w[active.index(i)] for i in perm[:3])
   assert {permute(w) for w in l}=={tuple(z[active.index(i)] for i in perm[:3]) for z in left}
   assert {permute(w) for w in rr}=={tuple(S[z[active.index(i)]] for i in perm[:3]) for z in right}
   out.append(bool(l&rr))
  assert expected==any(out)
  winners[expected]+=1
 assert all(winners)
 print('both orientation pair-code fixture counts:',winners)
if __name__=='__main__':main()
