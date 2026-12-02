from itertools import combinations,product
from fractions import Fraction

def powers(x):return x>=4 and x&(x-1)==0
def edges(*walks):
    return {tuple(sorted((a,b))) for walk in walks for a,b in zip(walk,walk[1:])}

def Pwalk(i,j):
    return list(range(i,j+1)) if i<=j else list(range(i,j-1,-1))

def build(L, a,b,c,d, ko,ki):
    E1=[a]+list(range(L+1,L+ko))+[b]
    E2=[c]+list(range(L+ko,L+ko+ki-1))+[d]
    E=edges(Pwalk(0,L),E1,E2)
    return E,E1,E2
def literal(w,E):
    return len(w)==len(set(w)) and edges(w)<=E

nested=crossed=equal=touch=0
for ko,ki,deficit in product((2,4,8),(2,4,8),range(1,8)):
 a=3;b=a+ko+deficit
 for c in range(1,b+2):
  d=c+ki+deficit;L=max(b,d)+3
  E,E1,E2=build(L,a,b,c,d,ko,ki)
  if a<=c<d<=b:
   # a->b on first ear; b->d on spine; d->c on second ear;
   # c->a on spine. Remove the repeated cycle endpoint.
   C=E1+Pwalk(b,d)[1:]+list(reversed(E2))[1:]+Pwalk(c,a)[1:]
   assert C[0]==C[-1] and literal(C[:-1],E)
   assert edges(C)<=E and len(C)-1==2*ko and powers(len(C)-1)
   nested+=1;equal+=int((a,b)==(c,d))
  if a<c<=b<d:
   P=Pwalk(0,a)+E1[1:]+Pwalk(b,c)[1:]+E2[1:]+Pwalk(d,L)[1:]
   assert literal(P,E) and P[0]==0 and P[-1]==L
   assert L-(len(P)-1)==2*(deficit-(b-c))
   crossed+=1;touch+=int(c==b)
assert equal and touch
print('Literal formula controls:',nested,'nested incl',equal,'equal;',crossed,'crossing incl',touch,'touches')

def graph(E):
    v=set(sum((list(e) for e in E),[]));G={a:set() for a in v}
    for a,b in E:G[a].add(b);G[b].add(a)
    return G
def cycles_through(E,v):
    G=graph(E);out=[]
    def go(P):
        if len(P)>=3 and v in G[P[-1]]:out.append(P)
        for x in G[P[-1]]-set(P):go(P+[x])
    go([v]);return out
Q2=set(combinations(range(4),2))-{(0,1)}
cap2=Q2|{(0,4),(1,4)}
C2=[P for P in cycles_through(cap2,4) if powers(len(P))]
assert C2 and all({P[1],P[-1]}=={0,1} for P in C2)
Q3=set(combinations(range(3),2))
cap3=Q3|{(0,3),(1,3),(2,3)}
C3=[P for P in cycles_through(cap3,3) if powers(len(P))]
assert C3 and len({tuple(sorted((P[1],P[-1]))) for P in C3})==3
for q,C,Q in [(4,C2,Q2),(3,C3,Q3)]:
 for P in C:
  u,v=P[1],P[-1]
  for r,s in [(9,10),(9,9)]:
   Ed=Q|{tuple(sorted((u,r))),tuple(sorted((v,s)))}
   L=[r]+P[1:]+[s]
   assert edges(L)<=Ed and len(L)-1==len(P)
   assert literal(L if r!=s else L[:-1],Ed)
print('Literal cap lifts verified for distinct/shared route endpoints')
for n in range(25,80):
 for m in range(25,80):
  N=2*(n+m)+13
  assert 2*n+1<N
  Q=(N-1+3)//4
  assert 2*Q>n
  if n<=m:assert 4*(n-1)+1<N
print('Strict-size and one-exception sample: 3,025 order pairs')
