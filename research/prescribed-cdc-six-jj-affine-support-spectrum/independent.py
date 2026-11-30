#!/usr/bin/env python3
from verify_v_line_projection import *
from itertools import permutations

def even_sublattice(n,u):
 return {x for x in range(1<<n) if not x&~u and x.bit_count()%2==0}

def maskline(r,u,d):
 v=[r.randrange(4) if j in u else 0 for j in range(N)]
 v[u[-1]]^=1^reduce(xor,v)
 V={tuple(v[j]^(d if j in u and s>>j&1 else 0) for j in range(N))
    for s in even_sublattice(N,sum(1<<j for j in u))}
 return V|{recol(w,TAU) for w in V}

def example(r,missing,d,shape):
 U=[j for j in range(N) if j!=missing];r.shuffle(U)
 return U[:shape]

def main():
 even=even_sublattice(N,63);parts=0
 for u,v in product(range(64),repeat=2):
  if u|v!=63 or not u&v:continue
  A=even_sublattice(N,u);B=even_sublattice(N,v)
  assert {a^b for a,b in product(A,B)}==even
  parts+=1
 rng=random.Random(544983);check=rankfull=0
 for _ in range(1000):
  missing=rng.sample(range(N),4)
  dirs=[rng.choice([1,2,3]) for _ in range(4)]
  supports=[]
  for m,d in zip(missing,dirs):
   supports.append(example(rng,m,d,rng.choice([2,3,4,4,4,4])))
  profiles=[maskline(rng,sorted(u),d) for u,d in zip(supports,dirs)]
  A=fork(profiles[0],profiles[1]);B=fork(profiles[2],profiles[3])
  full=False
  for right in (False,True):
   span={0}
   for i,(sup,d) in enumerate(zip(supports,dirs)):
    pal=LEFT if i%2==0 else RIGHT
    d=pal[d]
    if i>=2 and right:d=TAU[d]
    for j in sup[1:]:
     x=((d<<(2*sup[0]))^(d<<(2*j)))&1023
     span|={y^x for y in span}
   if len(span)==1024:full=True
  if full:
   assert A&B;rankfull+=1
  check+=1
 assert rankfull
 print('literal affine split checks',parts,'line-support rank full',rankfull,'of',check)
if __name__=='__main__':main()
