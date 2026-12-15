from functools import cache
@cache
def E(d,k):
 if d==0:return 0
 return max(E(d-1,a)+E(d-1,k-a)+min(a,k-a) for a in range(max(0,k-(1<<(d-1))),min(k,1<<(d-1))+1))
def part(n,maxpart):
 if n==0:yield ()
 for b in range(min(n,maxpart),0,-1):
  for p in part(n-b,b):yield (b,)+p
P=[p for p in part(9,4) if p.count(4)<=1 and len(p)<=7]
B=lambda p:sum(E(6,x) for x in p)
assert max(map(B,P))==7
assert [p for p in P if B(p)==7]==[(4,3,2)]
odd=lambda p:sum(x%2 for x in p)
assert max(B(p) for p in P if odd(p)>=5)==4
D={b:[p for p in part(18,8) if odd(p)==b] for b in (14,16,18)}
S=lambda p:sum(x*(x-1)//2 for x in p)
assert max(map(S,D[16]+D[18]))==3
assert {p for p in D[14] if S(p)>=7}=={(5,)+(1,)*13}
for a,mb in [(2,{14}),(4,{12,14})]:
 assert {a+16-2*j for j in range(a+1) if a+16-2*j<=14}==mb
print('parallel cap',7,'unique profile',(4,3,2),'odd>=5 cap',4)
print('boundary cap',14,'degree-five forced in boundary=14 odd>=5','profiles',len(P))
