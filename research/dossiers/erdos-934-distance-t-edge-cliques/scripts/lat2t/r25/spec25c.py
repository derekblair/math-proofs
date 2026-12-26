# Exact (rational) degree-10 moment window for given m0..m9, for the moment problem on [-6, 6] after
# removing the trivial atom at 6 (weight 1/n).
import sympy as sp
from fractions import Fraction as F
n=433
def window(m):
    M=[sp.Rational(m[r])-sp.Rational(6**r,n) for r in range(10)]; M[0]=sp.Rational(n-1,n)
    H5=sp.Matrix(5,5,lambda i,j:M[i+j]); b=sp.Matrix([M[5+i] for i in range(5)])
    L4=sp.Matrix(4,4,lambda i,j:36*M[i+j]-M[i+j+2]); c=sp.Matrix([36*M[4+j]-M[6+j] for j in range(4)])
    pdH=all(H5[:k,:k].det()>0 for k in range(1,6)); pdL=all(L4[:k,:k].det()>0 for k in range(1,5))
    Lo=(b.T*H5.inv()*b)[0]; Up=36*M[8]-(c.T*L4.inv()*c)[0]
    # convert the bounds on M10 back to bounds on m10
    sh=sp.Rational(6**10,n)
    return pdH,pdL,Lo+sh,Up+sh
if __name__=="__main__":
    for lab,m9,m10lo in (("core n222=6",6558,295344),):
        m=[1,0,6,0,66,0,876,0,14346,m9]
        pdH,pdL,lo,up=window(m)
        print(lab,"H5 PD",pdH,"L4 PD",pdL,"m10 window [%.2f, %.2f]"%(float(lo),float(up)),"profile m10 >=",m10lo)
