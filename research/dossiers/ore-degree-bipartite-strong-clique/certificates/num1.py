import numpy as np
def g(u,b): return u*(1-u)+b*u*u*(1-u)**2/(u*u+b*(1-u)**2)
def worst(b,N=600,M=400,K=200):
    best=(-1,None)
    for t in np.linspace(1e-4,1-1e-4,N):
        dmax=min(t,1-t)
        d=np.linspace(1e-5,dmax,M)[:,None]
        Emax=np.minimum(b*(1-t)**2, g(d/(1-t),b)*(1-t)**2)
        E=Emax*np.linspace(0,1,K)[None,:]
        val=t*(1-t)+E-(t/d)*E*E/(t*t+E)
        i=np.unravel_index(np.argmax(val),val.shape)
        if val[i]>best[0]: best=(val[i],(t,d[i[0],0],E[i]))
    return best
for b in [0.312028,0.30,0.2995,0.29906,0.2985]:
    print(b,worst(b))
