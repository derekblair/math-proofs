# Wall-2 arithmetic at k=4, Delta=D, delta=0 (refute |C| >= 57); T<=d enters base via 2T(2T+1) <= 2d(2d+1)
import sys
k=4; D=int(sys.argv[1])
def base(d,T,delta=0): return 2*d*D - d*(4*k-3-d) - 2*T*(2*T+1) + 2 - 2*delta
def bI(d,j): return D-3*k+3+d-2*j
def bII(d): return D-4*k+5+d
fails=[]
for d in (0,1,2):
  N=7-d
  for T in range(0,d+1):
    # Case 1: b=0 (m=N)
    if d==0:
        if not (base(d,T)>0): fails.append(("case1",d,T))
    else:
        if not (base(d,T) > d*(N-1)): fails.append(("case1",d,T,base(d,T),d*(N-1)))
    for b in range(1,N+1):
      m=N-b
      for j in range(0,m+1):
        L=2*max(bI(d,j),bII(d))*(b+j)+base(d,T)
        if m<=2:
          if not (L > (m-j)*(m-j-1)): fails.append(("2a",d,T,b,j,L))
        else:
          if not (L > (d+b)*(m-1)): fails.append(("2b",d,T,b,j,L,(d+b)*(m-1)))
print(fails)
