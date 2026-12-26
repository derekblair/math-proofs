import numpy as np, sys
sys.path.insert(0,'.')
import model
from model import S_F, amgm
def feasible_val(t,d,E,x):
    cX,cY,h,mA,NX,NY,eCC,gX,gY=x
    if min(x)<0: return -1
    k=t/d; c=cX+cY
    if h+mA>t*t+1e-12 or mA+NY+eCC>t*cX+1e-12 or NX+eCC>t*cY+1e-12 or gX<mA: return -1
    Pi=t*(1-t-c)-h-gX-gY
    if Pi<0: return -1
    R=t-h-E
    if (NX+eCC)>0 and (R<0 or t*eCC>cY*R+1e-12): return -1
    p=E/(h+E) if h+E>0 else 0; q=1-p
    Sub=amgm(h,E)-(min(p*p,q*q)/t)*max(0.0,t*(NX+eCC)-cY*max(R,0))
    if cX>0 and NY+eCC>0:
        slack=t*cX-NY-eCC; Sbest=1e9
        for lam in (0.25,0.5,1,2,4,8):
            eta=(slack+lam*gX)/cX; dc=max(0.0,t-eta); rc=eta/lam
            if dc<=0: continue
            z=rc+(Pi+gY)/dc; sf=S_F(h,E,t,dc,z)
            if sf<0: return -1
            Sbest=min(Sbest,sf)
        Sub=min(Sub,Sbest)
    if Pi<k*(E-Sub)-1e-12: return -1
    return h+mA+E+NX+NY+eCC
def opt(t,d,E,rng,iters=3000):
    best=-1; bx=None
    for _ in range(iters):
        x=np.array([rng.uniform(0,.3)*rng.integers(0,2),rng.uniform(0,.3)*rng.integers(0,2),rng.uniform(0,t*t),0,0,0,0,0,0])
        x[3]=rng.uniform(0,max(0,min(t*t-x[2],t*x[0])))
        x[6]=rng.uniform(0,max(0,min(t*x[0]-x[3],t*x[1])))
        x[5]=rng.uniform(0,max(0,t*x[0]-x[3]-x[6])); x[4]=rng.uniform(0,max(0,t*x[1]-x[6]))
        x[7]=x[3]+rng.uniform(0,.03)*rng.integers(0,2); x[8]=rng.uniform(0,.03)*rng.integers(0,2)
        v=feasible_val(t,d,E,x)
        if v>best: best,bx=v,x.copy()
    if bx is None: return -1,None
    step=0.02
    for _ in range(1500):
        y=bx+rng.normal(0,step,9)*(rng.random(9)<0.4)
        y=np.maximum(y,0)
        v=feasible_val(t,d,E,y)
        if v>best: best,bx=v,y
        else: step*=0.998
    return best,bx
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
    print(opt(0.4325,0.35955,0.08174,rng))
