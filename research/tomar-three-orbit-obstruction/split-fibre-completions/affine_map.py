import json
from itertools import product,combinations
from isomorphism import third
from independent import bits

def affine():
 A=list(product(range(3),repeat=3))
 return A,{tuple(sorted((i,j,A.index(tuple((-a-b)%3 for a,b in zip(A[i],A[j])))))) for i,j in combinations(range(27),2)}
def pre(G,D):
 U=set(G);out=[]
 while True:
  q=next(((D[a,b],a,b)for a,b in combinations(sorted(U),2)if D[a,b]not in U),None)
  if q is None:return U,out
  U.add(q[0]);out.append(q)
def main():
 W=json.load(open('THREE-WITNESS.json'));cross={tuple(t)for C in W['orthogonal'][0]for t in C}
 allsystems=json.load(open('ROOT0-SYSTEMS.json'))
 desired=next(s for s in allsystems if s['bases']==16)
 T=cross|{tuple(9*g+v for v in bits(a))for g,U in enumerate(desired['internal'])for a in U}
 a,Q=affine();E=third(Q);D=third(T)
 G=(0,1,3,9)
 U,steps=pre(G,E);assert len(U)==27
 for xyz in combinations(range(1,27),3):
  h=dict(zip(G,(0,*xyz)));U=set(h.values())
  for x,p,q in steps:
   e=D[tuple(sorted((h[p],h[q])))]
   if e in U:break
   U.add(e);h[x]=e
  else:
   if {tuple(sorted(h[u]for u in t))for t in Q}==T:
    print('root0 16-base non-original control is affine; explicit map',tuple(h[i]for i in range(27)))
    return
 raise ValueError('no affine chart')
if __name__=='__main__':main()
