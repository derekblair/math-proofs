# Numerical exploration (NOT rigorous) of the C-side refinement. sigma=1, O(1/sigma) terms dropped.
import numpy as np
rng=np.random.default_rng(0)
def amgm(h,E):
    return h*E/(h+E) if h+E>0 else 0.0
def S_F(h,E,t,dc,z):
    # (4): max over h_W,f_W of hW fW/(hW+fW) + (z/t)(E-fW); hW in [max(0,h-t z),h], fW in [0,E], hW+fW<=t(1-dc-z)
    cap=t*(1-dc-z)
    if cap<=0: return (z/t)*E if h-t*z<=0 else -1  # infeasible if K cannot be covered
    best=-1
    for fW in np.linspace(0,E,41):
        hlo=max(0.0,h-t*z); hhi=min(h,cap-fW)
        if hhi<hlo: continue
        for hW in np.linspace(hlo,hhi,21):
            val=(hW*fW/(hW+fW) if hW+fW>0 else 0)+(z/t)*(E-fW)
            best=max(best,val)
    return best
def evaluate(t,d,E,trials=20000):
    k=t/d; best=-1; arg=None
    for _ in range(trials):
        cX,cY=rng.uniform(0,0.3,2)*rng.integers(0,2,2)
        c=cX+cY
        h=rng.uniform(0,t*t)
        mA=rng.uniform(0,min(t*t-h,t*cX)) if cX>0 else 0.0
        eCC=rng.uniform(0,min(t*cX-mA,t*cY)) if cX>0 and cY>0 else 0.0
        NY=rng.uniform(0,t*cX-mA-eCC) if cX>0 else 0.0
        NX=rng.uniform(0,t*cY-eCC) if cY>0 else 0.0
        gX=mA+rng.uniform(0,0.05)*rng.integers(0,2); gY=rng.uniform(0,0.05)*rng.integers(0,2)
        Pi=t*(1-t-c)-h-gX-gY
        if Pi<0: continue
        R=t-h-E
        if cY>0 and R<0 and (NX+eCC)>0: continue      # C_Y cover impossible
        p=E/(h+E) if h+E>0 else 0; q=1-p
        SD=amgm(h,E)-(min(p*p,q*q)/t)*max(0.0,t*(NX+eCC)-cY*max(R,0))
        if cY>0 and t*eCC>cY*max(R,0)+1e-12: continue
        Sub=SD
        if cX>0 and NY+eCC>0:
            slack=t*cX-NY-eCC
            Sbest=1e9
            for lam in (0.5,1,2,4):
                eta=(slack+lam*gX)/cX
                dc=max(0.0,t-eta); rc=eta/lam
                if dc<=0: continue
                z=rc+(Pi+gY)/dc
                sf=S_F(h,E,t,dc,z)
                if sf<0: Sbest=-1; break
                Sbest=min(Sbest,sf)
            if Sbest<0: continue
            Sub=min(Sub,Sbest)
        if Pi < k*(E-Sub)-1e-12: continue
        val=h+mA+E+NX+NY+eCC
        if val>best: best=val; arg=dict(cX=cX,cY=cY,h=h,mA=mA,NX=NX,NY=NY,eCC=eCC,Pi=Pi)
    return best,arg
if __name__=='__main__':
    t,d,E=0.4325,0.35955,0.08174
    # NEW-1 value at this point for reference
    A=t*(1-t);k=t/d
    print('NEW-1 bound',min(A+E-k*E*E/(t*t+E),(A+E+np.sqrt((A+E)**2-4*k*E*E))/2))
    b,a=evaluate(t,d,E,60000); print('C-model',b,a)
