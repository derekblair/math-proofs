# Round 25: degree-10 moment test for cp = e = 0 profiles (radius-3 ball is a tree, N5 empty). See notes/SPEC_25.md.
#  m9  = sum over ordered N4-internal edges (x, x') of w(x) w(x')       (one flat step, at level 4)
#  m10 = 6*146^2 + sum_{y in N3} (16 + s_y)^2 + sum_{x in N4} t_x^2, where
#        s_y = sum over N4-children x' of y of w(x'), and sum_y s_y = sum_{x in N4} m_x w_x;
#        t_x = sum over N4-neighbours x' of x of w(x'), and sum_x t_x = sum_{x'} (6 - m_x') w_x'.
#  Lower bound on m10 by convexity. Upper bound: s_y <= 5*wmax, t_x <= q_x*wmax.
import pickle,sys
sys.path.insert(0,'../r21')
import numpy as np
from fractions import Fraction as F
from g6_enum import key
n=433
def minpsd(M,deg):
    k=deg//2
    H=np.array([[float(M[i+j]) for j in range(k+1)] for i in range(k+1)])
    L=np.array([[float(36*M[i+j]-M[i+j+2]) for j in range(k)] for i in range(k)])
    return min(np.linalg.eigvalsh(H).min()/np.abs(H).max(), np.linalg.eigvalsh(L).min()/np.abs(L).max())
def Mvec(m): 
    M=[F(m[r])-F(6**r,n) for r in range(len(m))]; M[0]=F(n-1,n); return M
def m10_window(m9base):
    # Feasible m10 interval given m0..m9 (Hankel lower bound, localizing upper bound), found by scanning.
    lo,hi=None,None
    for m10 in np.linspace(150000,600000,9001):
        if minpsd(Mvec(m9base+[m10]),10)>=-1e-12:
            lo=m10 if lo is None else lo; hi=m10
    return lo,hi
def data(p):
    E=p['E']
    vs=[(1,1,1,p['n111']),(2,2,2,p['n222']),(3,3,3,p['n333'])]+[(t[0],t[1],t[2],c) for t,c in p['types']]
    W2=sum(c*w*w for k,m,w,c in vs); SW=sum(c*m*w for k,m,w,c in vs); TW=sum(c*(6-m)*w for k,m,w,c in vs)
    wr={}
    for k,m,w,c in vs:
        if c: wr.setdefault(k,[w,w]); wr[k]=[min(wr[k][0],w),max(wr[k][1],w)]
    m9lo=m9hi=0
    for (a,b),cnt in E.items():
        if a>=1 and b>=1 and a+b>=6 and cnt and a in wr and b in wr and (a,b)!=(3,3) or ((a,b)==(3,3) and cnt):
            pass
    return vs,W2,SW,TW,wr
if __name__=="__main__":
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb')); keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
    for p in P:
        if key(p) not in keep or p['cp2'] or p['cp3'] or p['e']: continue
        if p['types'] not in ((((4,4,4,0),18),),(((4,4,4,0),19),)): continue
        print("profile n222",p['n222'],p['types'],"E",{k:v for k,v in p['E'].items() if v})
