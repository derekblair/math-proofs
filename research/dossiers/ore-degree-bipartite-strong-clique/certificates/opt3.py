import numpy as np
NT=801; tg=np.linspace(0,1,NT)
def g(u,b): return u*(1-u)+b*u*u*(1-u)**2/(u*u+b*(1-u)**2+1e-300)
def bnd(t,d,E):
    A=t*(1-t); k=t/d
    b1=A+E-k*E*E/(t*t+E)
    disc=(A+E)**2-4*k*E*E
    w=np.where(disc>=0,(A+E+np.sqrt(np.maximum(disc,0)))/2,-1.0)
    return np.minimum(b1,w)
def T(F,new1=True):
    new=np.zeros(NT)
    for i,t in enumerate(tg):
        if t<=0 or t>=1: continue
        s=1-t; dmax=min(t,s)
        d=np.linspace(1e-6,dmax*(1-1e-9),250)
        r=d[:,None]+(s-d[:,None])*np.linspace(1e-6,1,200)[None,:]
        C=np.max(np.interp(d[:,None]/r,tg,F)*r*r,axis=1)
        E=C[:,None]*np.linspace(0,1,300)[None,:]
        D=d[:,None]
        if new1: val=bnd(t,D,E)
        else: val=t*s+E-(t/D)*E*E/(t*t+E)
        new[i]=max(t*s,val.max())
    return np.minimum(new,F)
for new1 in []:
    b0=0.2982
    F=np.minimum(b0,g(tg,b0))
    for it in range(14):
        F=T(F,new1)
    print('new1',new1,'limit',F.max(),'at t',tg[F.argmax()],flush=True)
print('iterates new1:')
b0=0.2982; F=np.minimum(b0,g(tg,b0))
for it in range(8):
    F=T(F,True); print(it+1,F.max(),flush=True)
