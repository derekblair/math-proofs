P=(4,8,16)
def lifts(d,j):
 return [k for k in P if 2*d-j<=k<=3*d-2*j]
pal=[]
for d in range(3,13):
 pal.append([j for j in range(min(8,d)+1) if not lifts(d,j)])
assert pal[6]==[0,1,6,7,8] # d9
assert pal[7]==[0,1,2,3,8] # d10
tests=[(6,[4,5]),(7,[2,6]),(8,range(5)),(9,[2,3,4,5]),
       (10,[4,5,6,7]),(11,[6,7]),(12,[8])]
assert all(lifts(d,j) for d,J in tests for j in J)
M=lambda Q,I,B,S=0,R=0:4+8*Q+2*(I+B)-S-4*R
I=lambda beta:min(3,2*(5-beta))
B=lambda beta:min(3*beta//2,2 if beta==2 else 10)
assert [I(b)+B(b) for b in (0,2,3,4,5)]==[3,5,7,8,7]
assert max(I(b)+b for b in range(6))==6
assert M(1,3,2)==22 and 14+6<=22<14+9 and 21+6>22
assert M(1,2,0)==16<14+3
assert M(0,3,3,R=1)==12<14
assert M(0,0,5,R=1)==10<14 and M(0,0,4,R=1)==8<10
assert M(0,2,6)==20 and M(0,2,4)==16<17
assert M(0,3,3,S=1)==15<17 and M(0,0,5,S=1)==13<14
print("three-triangle: explicit lifting controls and exact dual/capacity budgets",
      sum(len(J) for _,J in tests))
