from itertools import combinations,product
def D(n):return n>=4 and n&(n-1)==0
def edge(a,b):return (min(a,b),max(a,b))
def walk(i,j):return list(range(i,j+1)) if i<=j else list(range(i,j-1,-1))
def E(P):return {edge(a,b) for a,b in zip(P,P[1:])}
def graph(e):
    g={}
    for a,b in e:g.setdefault(a,set()).add(b);g.setdefault(b,set()).add(a)
    return g
def spectrum(e,s,t):
    g=graph(e);out=set()
    def go(x,L,V):
        if x==t:out.add(L);return
        for y in g[x]-V:go(y,L+1,V|{y})
    go(s,0,{s})
    return out
n=0
for a,b in combinations(range(1,9),2):
 for c,d in combinations(range(1,9),2):
  L=10
  for k in (2,4,8):
   de=b-a-k
   if de<0 or d-c-de<2:continue
   A=[a]+list(range(11,10+k))+[b]
   B=[c]+list(range(10+k,10+k+(d-c-de)-1))+[d]
   G=E(walk(0,L))|E(A)|E(B)
   if a<=c<d<=b:
    W=A+walk(b,d)[1:]+B[::-1][1:]+walk(c,a)[1:]
    assert W[0]==W[-1] and len(set(W[:-1]))==len(W)-1
    assert E(W)<=G and len(W)-1==2*k and D(len(W)-1)
    n+=1
   if a<c<=b<d:
    W=walk(0,a)+A[1:]+walk(b,c)[1:]+B[1:]+walk(d,L)[1:]
    assert E(W)<=G and len(set(W))==len(W)
    assert L-(len(W)-1)==2*de-2*(b-c)
    n+=1
print('Literal nested/crossing offset controls:',n)
# Toy adjacency transform: cube minus edge as Q; terminal
# spectrum algebra only, not dyadic-free minimum-order example.
Q={edge(a,b) for a,b in combinations(range(8),2) if (a^b).bit_count()==1 and (a,b)!=(0,1)}
assert {1}|{p+2 for p in spectrum(Q,0,1)}==spectrum(Q|{(0,8),(8,9),(1,9)},8,9)
print('Literal adjacent-portal decomposition verified')
for n,m in product(range(25,80),repeat=2):
 for h in (n-2,n-1,n):
  assert 2*h-1<2*(n+m)+13
print('Strict local repair bounds checked on 9,075 size samples')
