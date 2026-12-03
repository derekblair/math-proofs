#!/usr/bin/env python3
from verify_five_seven import C,ES,S,SIG,W,dot,dy,four_records,lcm,nums,orbitlen,profiles
from itertools import combinations
from itertools import permutations
IDENT=tuple(range(6))
S6=list(permutations(IDENT))
def inv(p):return tuple(p.index(i)for i in IDENT)
def chain(p,q):return tuple(q[v]for v in p)
def prod(c,lab):
 g=(IDENT,)*3+lab;ans=IDENT
 for u,v in zip(c,c[1:]+c[:1]):
  x=g[ES.index(tuple(sorted((u,v))))]
  ans=chain(ans,x if u<v else inv(x))
 return ans
def bad(p):
 return all(not dy(orbitlen(p,i)) for i in IDENT)
B=[z for z in S6 if bad(z)]
def eclasses(sig):
 for f in [(1,2,3,4,5,0),(1,2,0,4,5,3)]:
  cyc=[z for z in S6 if chain(z,f)==chain(f,z)]
  for g in B:
   gg=[(chain(chain(inv(z),g),z),z)for z in cyc]
   if g!=min(u for u,z in gg):continue
   stab=[z for u,z in gg if u==g]
   for h in B if 2 in sig else S6:
    if h!=min(chain(chain(inv(z),h),z)for z in stab):continue
    lab=f,g,h
    if all(bad(prod(C[k],lab))for k in sig):yield lab
def types(e):
 G=[[]for _ in range(24)]
 for j,((a,b),v) in enumerate(zip(ES,(IDENT,)*3+e)):
  for k in IDENT:
   x=6*a+k;y=6*b+v[k]
   G[x].append((y,j));G[y].append((x,j))
 V=[0]*6;Q=set()
 def go(a,t,U,L):
  for b,j in G[a]:
   if b==t and L>=3:
    V[j]+=1;Q.add(tuple(V));V[j]-=1
   elif b>t and not(U>>b&1):
    V[j]+=1;go(b,t,U|1<<b,L+1);V[j]-=1
 for a in range(24):go(a,a,1<<a,1)
 return Q

def verify():
    out=[]
    for ids in SIG:
        A=S.Matrix([W[j]for j in ids]);I=four_records(A)
        assert max(sum(map(abs,r)) for r in I)<8
        F={b:cl for b,cl in profiles(5,3) if all(dot(t,b)>0 for t in I)}
        K=[nums(z)[0]for z in A.nullspace()]
        j=next(j for j in combinations(range(6),5) if A[:,list(j)].det())
        Lrows=[nums(w)for w in A[:,list(j)].T.inv().tolist()]
        den=lcm(*(d for w,d in Lrows))
        residual=0
        for lab in eclasses(ids):
            residual+=1;R=set()
            for v in types(lab):
                if any(dot(k,v) for k in K):continue
                r=tuple(dot(w,[v[z]for z in j])*(den//d)for w,d in Lrows)
                if min(r)<0 or not dy(den):continue
                assert all(sum(r[i]*W[t][a]for i,t in enumerate(ids))==den*v[a] for a in range(6))
                R.add(r)
            for b,cl in F.items():
                assert any(dy(dot(r,b)) and len({q for x,q in zip(r,cl)if x})==1 for r in R),(ids,lab,b)
        out.append((ids,len(F),residual,len(F)*residual))
    return out
if __name__=="__main__":
    out=verify()
    assert out==[((0,1,2,3,4),160,257,41120),
                 ((0,1,2,4,5),63,257,16191),
                 ((0,1,4,5,6),72,352,25344)]
    print("six-sheet",out,flush=True)
