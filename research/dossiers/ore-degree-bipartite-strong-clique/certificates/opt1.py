import numpy as np
def g(u,b): return u*(1-u)+b*u*u*(1-u)**2/(u*u+b*(1-u)**2)
def worst(b,scap=False,N=500,M=400,K=300):
    best=(-1,None)
    for t in np.linspace(1e-4,1-1e-4,N):
        s=1-t; dmax=min(t,s)
        d=np.linspace(1e-5,dmax*(1-1e-9),M)[:,None]
        Emax=np.minimum(b*s*s, g(d/s,b)*s*s)
        E=Emax*np.linspace(0,1,K)[None,:]
        S=t*t*E/(t*t+E)
        if scap: S=np.minimum(S,t*d)
        val=t*(1-t)+E-(t/d)*(E-S)
        i=np.unravel_index(np.argmax(val),val.shape)
        if val[i]>best[0]: best=(val[i],(t,d[i[0],0],E[i]))
    return best
def fixed(scap):
    lo,hi=0.25,0.3121
    for _ in range(30):
        m=(lo+hi)/2
        if worst(m,scap,200,160,120)[0]<=m: hi=m
        else: lo=m
    return hi
print('base fixed',fixed(False)); print('with S<=t d cap',fixed(True))
