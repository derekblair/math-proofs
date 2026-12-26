"""Independent arithmetic audit of the clipped-context buffered substitution."""
from itertools import product
from random import Random
from math import comb,factorial

def mul(A,B):
 d=len(A);return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(d)) for j in range(d)) for i in range(d))
def clip(A):return tuple(tuple(min(x,2) for x in row) for row in A)
def mat(F,d=3):return tuple(tuple(i) for i in zip(*[iter(F)]*d))
def multiply(A):
 H=A[0]
 for B in A[1:]:H=mul(H,B)
 return H
def enum_idem(d):
 for s in product(range(3),repeat=d*d):
  A=mat(s,d)
  if clip(mul(A,A))==A:yield A
def post(R,E):return {j for i in R for j in range(len(E)) if E[i][j]}
def pre(L,E):return {i for i in range(len(E)) for j in L if E[i][j]}

def power_entries(B,U,t):
 d=len(B);identity=tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
 A=tuple(tuple(B[i][j] if i in U and j in U else 0 for j in range(d)) for i in range(d))
 M=identity
 for _ in range(t):M=mul(M,A)
 def profile(i,j):
  series={}
  def dfs(x,s,h,w):
   if x==j:
    series[s,h]=series.get((s,h),0)+w;return
   for y in U:
    if y!=x and A[x][y]:dfs(y,s+1,h+int(bool(A[y][y])),w*A[x][y])
  dfs(i,0,int(bool(A[i][i])),1)
  return series
 flat=[]
 for i in U:
  for j in U:
   D=profile(i,j)
   exact=sum(w*(comb(t-s+h-1,h-1) if h else int(t==s))
             for (s,h),w in D.items() if t>=s)
   assert M[i][j]==exact
   if t>=2*d:
    P=sum(w*t**(h-1) for (s,h),w in D.items() if h)
    assert M[i][j]<=P<=(2**(d-1))*factorial(d-1)*M[i][j]
   flat.append(exact)
 return len(flat)

def main():
 rng=Random(61198);cases=[0,0]; powers=0
 types=list(enum_idem(3))
 for T in types:
  d=len(T)
  for _ in range(20):
   R={i for i in range(d) if rng.getrandbits(1)}
   L={i for i in range(d) if rng.getrandbits(1)}
   U=post(R,T)&pre(L,T)
   if not U:continue
   m=rng.randrange(5,12);kept=range(1,m-1,2)
   def cgen(i,j,x,lite):
    if x!=2:return x
    return rng.randrange(100,201) if lite and i in U and j in U else rng.randrange(2,500)
   def gen(lite=False):return tuple(tuple(cgen(i,j,x,lite) for j,x in enumerate(row)) for i,row in enumerate(T))
   A=[gen(i in kept) for i in range(m)];old=multiply(A)
   if any(T[i][i]==2 for i in U):
    assert max(old[i][j] for i in R for j in L)>=2**(m-2)
    cases[0]+=1
   else:
    assert not any(i!=j and T[i][j] and T[j][i] for i in U for j in U)
    C=tuple(tuple(x for x in row) for row in T)
    B=A[kept[0]]
    comp=([C,B]*len(kept))+[C]
    new=multiply(comp)
    assert clip(old)==clip(new)==T
    assert all(new[i][j]<=4*2**(d-1)*old[i][j] for i in R for j in L)
    cases[1]+=1
    for t in (0,1,3,6,11):powers+=power_entries(mul(B,C),U,t)
 print(len(types),'idempotent types; heavy/light context cases',cases)
 d=4;C=tuple(tuple(1 if i==j else 2 if i<j else 0 for j in range(d)) for i in range(d))
 for H in (2,10,100,1000):
  B=tuple(tuple(H if (i,j) in {(0,1),(2,3)} else C[i][j] for j in range(d)) for i in range(d))
  assert clip(B)==C and clip(mul(C,C))==C
  assert mul(B,B)[0][3]==4*H+4 and multiply([B,C,B])[0][3]>=2*H**2
 print('unspaced comparison counterexample verified; light power exact entry checks:',powers)
if __name__=='__main__':main()
