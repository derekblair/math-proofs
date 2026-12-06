# Re-use the audited t=3 budget (tstab_budget.py), but with a general degree-4 test h (same sign pattern +,-,+,+,- so every
# per-j bound keeps its direction). Search h >= 0 on [-1,1] maximising eps0. Nothing else in the chain changes.
import sys, numpy as np
sys.path.insert(0,'..')
from mpmath import mp, mpf
import importlib.util, io, contextlib
src=open('../tstab_budget.py').read().split('print("Formal check')[0]
src=src.replace("    c=[mpf(1)/16,mpf(-1)/2,mpf(15)/16,mpf(1)/2,mpf(-1)]\n","")
src=src.replace("def budget(eps, verbose=False):","def budget(eps, verbose=False, c=None):")
ns={}; exec(src,ns); budget=ns['budget']
def eps0(c):
    c=[mpf(x) for x in c]
    lo,hi=mpf(-120),mpf(-1)
    for _ in range(60):
        mid=(lo+hi)/2
        try: ok=budget(mpf(10)**mid,c=c)[0]<0
        except AssertionError: ok=False
        if ok: lo=mid
        else: hi=mid
    return float(lo)
P=np.polynomial.polynomial
xs=np.linspace(-1,1,20001)
def hpos(c): return P.polyval(xs,c).min()>=-1e-12
neon=[1/16,-1/2,15/16,1/2,-1]
print("Neon h: log10 eps0 =",eps0(neon))
# family h=(1-u^2)(u-a)^2 *s, and LP-optimal tolerance h; then local random search over Lukacs-param
best=(eps0(neon),neon)
for a in np.linspace(0.12,0.32,21):
    c=list(P.polymul([1,0,-1],P.polypow([-a,1],2)))
    e=eps0(c)
    if e>best[0]: best=(e,c)
print("best (1-u^2)(u-a)^2: log10 eps0=",best[0]," c=",np.round(best[1],5))
rng=np.random.default_rng(0)
def lukacs(p):  # h = s^2 + (1-u^2) r^2, deg s<=2, deg r<=1
    s=p[:3]; r=p[3:]
    c=P.polyadd(P.polymul(s,s),P.polymul([1,0,-1],P.polymul(r,r))); c=np.pad(c,(0,5-len(c)))[:5]
    return list(c/abs(c[4]) if c[4]!=0 else c)
# start from best family member: s=0? use random restarts
cur=None; curv=-1e9
for it in range(400):
    p=rng.normal(size=5); c=lukacs(p)
    if not (c[0]>0 and c[1]<0 and c[2]>0 and c[3]>0 and c[4]<0): continue
    v=eps0(c)
    if v>curv: curv,cur=v,p
step=0.3
for it in range(1500):
    q=cur+rng.normal(size=5)*step; c=lukacs(q)
    if not (c[0]>0 and c[1]<0 and c[2]>0 and c[3]>0 and c[4]<0): continue
    v=eps0(c)
    if v>curv: curv,cur=v,q
    if it%300==299: step*=0.5
c=lukacs(cur); print("random-search Lukacs h: log10 eps0 =",curv," c=",np.round(c,5)," h>=0:",hpos(c))
