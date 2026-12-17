# Round 25: diameter-4 spectral moment test (closed-walk moments up to length 8). See notes/SPEC_25.md.
import pickle,sys
sys.path.insert(0,'../r21')
import numpy as np
from fractions import Fraction as F
from g6_enum import key
n=433
def moments(p):
    # Per-root closed-walk counts W_r(v), r = 0..8, as [lo, hi] intervals (exact when e = 0 and cp = 0).
    cp2,cp3,e,lam2=p['cp2'],p['cp3'],p['e'],p['lam2']
    c6=cp2+3*cp3
    sd=2*cp2+6*cp3                      # sum_z delta_z over N2
    w2=p['n111']*1+p['n222']*4+p['n333']*9+sum(c*t[2]**2 for t,c in p['types'])
    m6=876+2*c6
    m7=(2*(e+lam2), 2*(e+lam2+2*e))     # 2 * sum over lateral edges of p(y) p(y')
    base8=66**2+30*256+32*sd+w2
    m8=(base8+sd+2*e, base8+sd*sd+18*e*e)   # + sum delta^2 + sum L_y^2
    return m6,m7,m8
def hank(M):
    H=np.array([[M[i+j] for j in range(5)] for i in range(5)],dtype=float)
    L=np.array([[36*M[i+j]-M[i+j+2] for j in range(4)] for i in range(4)],dtype=float)
    return np.linalg.eigvalsh(H).min(), np.linalg.eigvalsh(L).min()
def test(m6,m7,m8):
    m=[1,0,6,0,66,0,m6,m7,m8]; M=[m[r]-F(6**r,n) for r in range(9)]; M[0]=F(n-1,n)
    return hank(M)
if __name__=="__main__":
    P=pickle.load(open('/var/tmp/e934/r21_prof4.pkl','rb'))
    keep=pickle.load(open('/var/tmp/e934/r24_s2e_alive_keys.pkl','rb'))
    worst=None; cnt=0
    for p in P:
        if key(p) not in keep: continue
        m6,(a7,b7),(a8,b8)=moments(p); cnt+=1
        # The minimum eigenvalues are concave in (m7, m8), so their maximum is not at a corner. Scan a grid
        # (this is only the screening step).
        best=max((min(test(m6,m7,m8)),m7,m8) for m7 in range(a7,b7+1) for m8 in range(a8,b8+1,max(1,(b8-a8)//10)))
        if worst is None or best[0]<worst[0]: worst=(best[0],p['cp2'],p['cp3'],p['e'],p['types'])
        if cnt<=4 or best[0]<0: print("profile",(p['cp2'],p['cp3'],p['e'],p['n222']),p['types'][:3],"m8",(a8,b8),"min-eig(best)",round(best[0],4))
    print("profiles",cnt,"worst",worst)
    print("tree-like reference (m8 = 12786):",test(876,0,12786))
