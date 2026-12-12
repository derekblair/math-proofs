from itertools import combinations
from math import comb

P=(4,8,16)
def lift(d,j):
 assert 0<=j<=d
 return tuple(k for k in P if 2*d-j<=k<=3*d-2*j)
def allowed(d):
 return [j for j in range(min(d,7)+1) if not lift(d,j)]
assert [allowed(d) for d in range(3,12)]==[
 [1,3],[3],[0,1,4,5],[2,3,6],[3,4,5,7],[5,6,7],[0,1,6,7],[0,1,2,3],[0,1,2,3,4,5]]
L=[(4,range(3),8),(5,[3],8),(6,[1],16),(6,[4,5],8),
   (7,[2],16),(7,[6],8),(8,range(5),16),(9,range(2,6),16),
   (10,range(4,8),16),(11,[6,7],16)]
assert all(k in lift(d,j) for d,J,k in L for j in J)
assert all(not lift(8,j) for j in (5,6,7))

U=set(range(7)); Q=({0,1,2},{3,4,5})
for size in (2,3,6):
 for A0 in combinations(U,size):
  A=set(A0)
  if all(len(A&q)<=2 and (not A&q or not lift(8,len(A|q))) for q in Q):
   assert size==3 and 6 in A and all(len(A&q)==1 for q in Q)
for size in (3,4,5,7):
 for A0 in combinations(U,size):
  A=set(A0)
  if all(len(A&q)<=2 and (not A&q or not lift(9,len(A|q))) for q in Q):
   assert size==5 and 6 in A and all(len(A&q)==2 for q in Q)

def D(T,Q=0,B=0,S=0,R=0,I=0,a=0):return 8*T-20+8*Q+2*B-S-4*R+2*I+2*a
def E(T,Q=0,S=0,R=0,I=0,a=0,b=0):return 15*T+I+14*Q+2*S-2*R-30+2*a+b
assert D(4,I=4)==20 and D(4,Q=1,I=4)==28
assert 28<7*4+3*2 and 7*3+3*2<=28<7*3+3*3
assert 1+3+3<12 and 7+2<12
assert D(3,B=4)==12 and D(3,B=6)==16 < 2*7+3
assert D(3,Q=1,B=1,I=3)==20
assert E(2,R=1,I=0)==-2 and E(2,R=1,I=2)==0
assert E(2,I=0,b=2)==2
assert max(2*p+2*s+b for p in (0,1) for s in range(4) for b in range(3) if p+s+b<=3)==6
assert D(2,B=6,I=2)==12 and D(2,B=5,I=2,S=1)==9
assert D(2,B=4,I=2)==8
assert D(2,Q=1,B=4,I=2)==16 and D(2,Q=1,B=1,I=2)==10

assert E(1,I=1,S=6)<0
assert max(6-4*h+h*(h-1)+2 for h in (1,2,3))==4
assert E(1,Q=1,I=1,S=1)==2
assert max(D(1,Q=1,B=(10-2*h-3*s)//2,S=s,I=1,a=comb(h,2))
 for h in (1,2) for s in (0,1))==6
assert D(1,Q=2,B=1,I=1)==8

assert 6*comb(3,2)+comb(2,2)==19
assert 2*(19-comb(5,2))>3*5
assert all(3*(14-30)+7*h<0 for h in range(5))
q1=[]
for h in range(4):
 cap=(12-2*h) if h<3 else 4
 q1.append(max(2*s+h*(h-1)+h*b for s in range(5) for b in range(7)
               if 3*s+2*b<=cap))
assert q1==[8,6,10,12]
assert max(E(0,Q=2,S=s,a=1,b=2*(1-s)) for s in (0,1))==2
print("raw seven-U palettes:",[allowed(d) for d in range(3,12)])
print("exact cycle-length controls:",sum(len(J) for _,J,_ in L))
print("two-square subsets and arithmetic budgets replayed; one-square T0 maxima:",q1)
print("all T=0..4 branches excluded; T>=5: companion envelope")
