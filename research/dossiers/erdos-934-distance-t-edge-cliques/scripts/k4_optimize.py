# Best degree-4 test h>=0 on [-1,1] (Lukács form h = s^2 + (1-u^2) r^2, deg s<=2, deg r<=1) for the per-root
# first-order form K = Σ_j c_j S_j, S = (36, 9, 2.25, 0.5625, 1.40625) (psi=(-1/2)^d). Maximise tol = -K/Σ|c_j|S_j.
import numpy as np
S=np.array([36,9,2.25,0.5625,1.40625])
P=np.polynomial.polynomial
def coeffs(p):
    s=p[:3]; r=p[3:]
    c=P.polyadd(P.polymul(s,s),P.polymul([1,0,-1],P.polymul(r,r)))
    return np.pad(c,(0,5-len(c)))[:5]
def tol(p):
    c=coeffs(p); d=np.abs(c)@S
    return -(c@S)/d if d>0 else -1
rng=np.random.default_rng(1); best=(-9,None)
for it in range(20000):
    p=rng.normal(size=5); t=tol(p)
    if t>best[0]: best=(t,p)
p=best[1]; step=0.5
for it in range(60000):
    q=p+rng.normal(size=5)*step; t=tol(q)
    if t>best[0]: best=(t,q); p=q
    if it%5000==4999: step*=0.6
c=coeffs(best[1]); c=c/np.abs(c).max()
print('best deg-4 tolerance',round(best[0],5),' coeffs (u^0..u^4)',np.round(c,4),' roots',np.round(np.roots(c[::-1]),3))
cN=np.array([1/16,-1/2,15/16,1/2,-1]); print('Neon h: tolerance',round(-(cN@S)/(np.abs(cN)@S),5))
