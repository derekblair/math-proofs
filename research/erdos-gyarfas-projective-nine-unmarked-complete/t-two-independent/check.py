from itertools import combinations, combinations_with_replacement
P=(4,8,16)
def hit(d,j):return any(2*d-j<=p<=3*d-2*j for p in P)
for (d,j),(e,k) in combinations_with_replacement([(6,3),(7,5),(8,6),(8,7)],2):
 for s in (0,1):
  if j+k-1-s<=9:assert hit(d+e-3,j+k-2-s)
assert hit(11,8) and 4+3*3<4*4
assert hit(10,6) and hit(10,7) and hit(11,7) and hit(11,8)
d=lambda q,i,b,a=0,s=0,r=0:-4+8*q+2*(i+b+a)-s-4*r
assert d(2,2,1)==18 and d(1,2,6)==20 and d(1,2,4,s=1)==15
assert d(1,2,2)==12 and d(1,2,2,a=1)==14
assert d(0,2,2,a=1)==6 and d(0,0,3,a=3)==8
assert d(0,0,2,a=6)==12 and d(0,2,3)==6 and d(0,0,2,a=3)==6
assert all(not (21-4*S-9*R>=10 and 2+2*S-2*R>=10)
           for S in range(8) for R in range(5))
assert all(not (21-4*S-9*R>=14 and 2+2*S-2*R>=12)
           for S in range(8) for R in range(5))
occ={}
for A in combinations_with_replacement(range(1,4),7):
 if sum(A)!=16:continue
 D=sum(a*(a-1)//2 for a in A)
 if D<=12:occ[D]=A
assert occ=={11:(2,2,2,2,2,3,3),12:(1,2,2,2,3,3,3)}
# Exact independent corroboration of the h=4 degree-2 support argument.
V=set(range(7));H=[set(x) for x in combinations(V,4)]
D=0; L=0
for F in combinations(H,4):
 if any(len(a&b)>2 for a,b in combinations(F,2)):continue
 deg={v:sum(v in f for f in F) for v in V}
 if not all(1<=x<=3 for x in deg.values()):continue
 D+=1
 pairs=[set(s) for s in combinations(V,2) if all(deg[v]<=2 for v in s)
        and all(not set(s)<=f for f in F)]
 if any(not (a&b) for a,b in combinations(pairs,2)):
  L+=1
  assert sorted(deg.values())==[2,2,2,2,2,3,3]
assert (D,L)==(2100,1260)
print("nine-unmarked T2: corner, heavy overlap and dual budgets pass")
