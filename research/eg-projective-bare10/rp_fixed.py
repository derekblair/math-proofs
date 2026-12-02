from model import build, anyadj

def model(N,chi,b):
 F,Y,labels,A,B,C,H,w=build(N//2+chi-1,'N')
 n=len(F)+len(Y)
 A=[v[:n] for v in A]
 C=[v[:n] for v in C]
 B=list(B);H=list(H)
 B[:4]=[3*b,6*chi,0,b]
 H=[x*b for x in H]
 A.append([-x for x in w[:n]]);B.append(3*N)
 z=N//2+chi
 for degree in range(3,z):
  for r in range(2,z):
   if r*(degree-r+1)>N:
    C.append([int(x[0]>=degree) for x in F]+[0]*len(Y));H.append(r-1)
    break
 # Direct dual-state neighbor pressure for universal faces: if x>0 all
 # other faces must be compatible. Two incompatible palettes cannot coexist
 # with a universal palette. When a universal type is incompatible with
 # itself, add a simple upper bound of one, no binary variables needed.
 for i,x in enumerate(F):
  if x[0]!=z-1 or anyadj(x,x):continue
  C.append([int(i==j) for j in range(n)]);H.append(1)
 if N==12 and chi==1:
  C.append([int(x[0]==5) for x in F]+[0]*len(Y));H.append(5)
 if N!=20 or chi!=1:return A,B,C,H,n,F,Y
 high=[(i,x) for i,x in enumerate(F) if x[0]>=8]
 for q in A+C:q.extend([0]*len(high))
 n0=n;n+=len(high)
 for k,(i,x) in enumerate(high):
  r=[0]*n;r[i]=1;r[n0+k]=-z;C.append(r);H.append(0)
  r=[0]*n;r[i]=-1;r[n0+k]=1;C.append(r);H.append(0)
  r=[0]*n;r[n0+k]=1;C.append(r);H.append(1)
  r=[int(not anyadj(x,y)) for y in F]+[0]*(n-len(F))
  r[n0+k]=x[0]+1;C.append(r);H.append(z+int(not anyadj(x,x)))
 return A,B,C,H,n,F,Y
