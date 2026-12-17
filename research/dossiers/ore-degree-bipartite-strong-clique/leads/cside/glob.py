import numpy as np, sys
sys.path.insert(0,'.'); sys.path.insert(0,'../sc')
from scan import opt
# cap from NEW-1 limit function (numerical) -- recompute quickly
NT=401; tg=np.linspace(0,1,NT)
def g(u,b): return u*(1-u)+b*u*u*(1-u)**2/(u*u+b*(1-u)**2+1e-300)
F=np.minimum(0.2975,g(tg,0.2975))
def cap(t,d):
    s=1-t; r=d+(s-d)*np.linspace(1e-6,1,200)
    return np.max(np.interp(d/r,tg,F)*r*r)
rng=np.random.default_rng(5); best=(0,None)
for t in np.linspace(0.38,0.48,6):
    for d in np.linspace(0.25,min(t,1-t)*0.999,5):
        C=cap(t,d)
        for E in np.linspace(0.3,1,4)*C:
            v,_=opt(t,d,E,rng,1500)
            if v>best[0]: best=(v,(t,d,E)); print(best,flush=True)
print('max',best)
