import numpy as np
b0=0.2991
NT=801
tg=np.linspace(0,1,NT)
def g(u,b): return u*(1-u)+b*u*u*(1-u)**2/(u*u+b*(1-u)**2+1e-300)
F=np.minimum(b0,g(tg,b0)); F=np.maximum(F,0)
def Fi(u): return np.interp(u,tg,F)
def T(F):
    new=np.zeros(NT)
    for i,t in enumerate(tg):
        if t<=0 or t>=1: new[i]=t*(1-t); continue
        s=1-t; dmax=min(t,s)
        d=np.linspace(1e-6,dmax*(1-1e-9),250)
        # cap C(t,d)=sup_{r in (d,s]} F(d/r) r^2
        r=d[:,None]+(s-d[:,None])*np.linspace(1e-6,1,200)[None,:]
        C=np.max(np.interp(d[:,None]/r,tg,F)*r*r,axis=1)
        E=C[:,None]*np.linspace(0,1,250)[None,:]
        val=t*s+E-(t/d[:,None])*E*E/(t*t+E)
        new[i]=max(t*s,val.max())
    return np.minimum(new,F)
for it in range(12):
    F=T(F); print(it,F.max(),tg[F.argmax()],flush=True)
np.save('Fiter.npy',F)
