from itertools import chain,combinations
from exactfive import d,hits

def ap(a,s):
    S={a+j*s for j in range(5)}
    return (all(not d(x+j) for x in S for j in (3,5,6,8))
            and hits(S,(0,1,2,4)) and hits({x+y+z for x in S for y in S for z in S},(3,)))
assert all(not ap(a,s) for a in range(3,150) for s in range(1,150))
print('AP proof bounded integer controls:',147*149)
C=0
for k in (1,2):
 for span in range(k+1,21):
  for e in range(1,span+1):
   i=2;j=i+e;L=j+span+2
   add1=[L+1] if k==2 else [];add2=[L+2] if k==2 else []
   G=[{u,v} for u,v in zip(range(L),range(1,L+1))]
   R1=[i]+add1+[i+span];R2=[j]+add2+[j+span]
   for S in (R1,R2):G.extend(set(x) for x in zip(S,S[1:]))
   P=list(range(i))+R1+list(range(i+span-1,j-1,-1))+R2[1:]+list(range(j+span+1,L+1))
   if e==span:
    P=list(range(i))+R1+R2[1:]+list(range(j+span+1,L+1))
   assert len(set(P))==len(P) and P[0]==0 and P[-1]==L
   assert all({x,y} in G for x,y in zip(P,P[1:]))
   assert L-(len(P)-1)==2*e-2*k
   if e<span:
    S=R1+list(range(i+span+1,j+span+1))+R2[-2::-1]+list(range(j-1,i,-1))
    assert len(set(S))==len(S)
    assert all({x,y} in G for x,y in zip(S,S[1:]+S[:1]))
    assert len(S)==2*e+2*k
   C+=1
print('Literal crossing chord/ear controls:',C)
