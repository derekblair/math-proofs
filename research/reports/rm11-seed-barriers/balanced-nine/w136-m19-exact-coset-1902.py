from math import comb, lcm
from fractions import Fraction as Q
from itertools import product

N=19
J=range(0,20,2)
K=[[sum((-1)**i*comb(a,i)*comb(N-a,j-i)
        for i in range(max(0,j-(N-a)),min(j,a)+1))
      for a in range(10)] for j in J]

def profiles():
    # Subtract baseline from sum across all 255 nonzero linear forms.
    budget=256*N-N*N-255
    for a in range(min(255,budget//48)+1):
        for b in range(min(255-a,(budget-48*a)//24)+1):
            c,r=divmod(budget-48*a-24*b,8)
            d=255-a-b-c
            if r or d<0: continue
            C=(1,0,0,0,0,0,a,b,c,d)
            q=[sum(x*y for x,y in zip(row,C)) for row in K]
            if all(x>=0 and x%256==0 for x in q):
                yield C,[x//256 for x in q]

positions=[K[0],K[1],K[2],[int(i%3==2) for i in range(10)]]
mat=[[Q(x) for x in a[6:]]+[Q(i==j) for j in range(4)] for i,a in enumerate(positions)]
for col in range(4):
    k=next(k for k in range(col,4) if mat[k][col])
    mat[k],mat[col]=mat[col],mat[k]
    mat[col]=[x/mat[col][col] for x in mat[col]]
    for k in range(4):
        if k==col:continue
        z=mat[k][col]
        mat[k]=[x-z*y for x,y in zip(mat[k],mat[col])]
L=lcm(*(x.denominator for row in mat for x in row[4:]))
M=[[int(L*x) for x in row[4:]] for row in mat]
assert [[sum(M[a][k]*positions[k][6+b] for k in range(4)) for b in range(4)] for a in range(4)]==[[L*(a==b) for b in range(4)] for a in range(4)]

def vectors(D,w):
    if D[1]!=0: raise AssertionError(D)
    for b0,b1,b2,b3 in product(range(2),range(2),range(2),range(7)):
        if b0+b1+b2>1:continue
        if (b0 or b1 or b2) and b3:continue
        # Minimum distance 6 permits no overlap between a weight-4 word
        # and a weight-2/3 word, and no shared pair between weight-4 words.
        available=19-2*b2-3*b3
        for b4 in range(1+(0 if b0 or b1 else comb(available,2)//6)):
            for b5 in range(1+(0 if b0 else w-b2)):
                B=(b0,b1,b2,b3,b4,b5)
                partial=[sum(x*y for x,y in zip(row,B)) for row in positions]
                for c4 in range(-D[2],D[2]+1,2):
                    rhs=[256-partial[0],-partial[1],256*c4-partial[2],w-partial[3]]
                    out=[sum(x*y for x,y in zip(row,rhs)) for row in M]
                    if any(v<0 or v%L for v in out):continue
                    V=B+tuple(v//L for v in out)
                    assert sum(V)==256 and V[2]+V[5]+V[8]==w
                    for a,row in zip(D,K):
                        v=sum(x*y for x,y in zip(row,V))
                        if abs(v)>256*a or (v-256*a)%512:break
                    else:
                        yield V

A=list(profiles())
assert len(A)==23 and all(C[6]>0 for C,D in A)
for w in (24,27):
    accepted=[]
    for C,D in A:
        V=set(vectors(D,w))
        if V:accepted.append((C[6:],len(V)))
    assert (len(accepted),sum(n for _,n in accepted))=={24:(8,19),27:(12,58)}[w]
    print('corrections',w,'remaining unsigned profiles',len(accepted),'of',len(A),'signed weight profiles',sum(n for _,n in accepted),flush=True)
    for a,b in accepted:print(a,b,flush=True)
