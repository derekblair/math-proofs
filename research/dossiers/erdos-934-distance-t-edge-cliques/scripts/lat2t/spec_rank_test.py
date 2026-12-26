# sanity test of Lemma 1.1 (BEYOND_2T): ||C^deg||_F/j >= (1-tau)/sqrt(r_delta) - 2 sqrt(tau) - tau
import numpy as np, random
rng=np.random.default_rng(1); worst=1e9
for it in range(3000):
    k=rng.integers(1,6); n_per=rng.integers(2,8); n=k*n_per; j=rng.integers(2,12)
    A=np.zeros((n,n)); sides=rng.integers(0,2,n)
    for a in range(n):
        for b in range(a+1,n):
            same=(a//n_per==b//n_per)
            p=(0.8 if sides[a]!=sides[b] else 0.05) if same else 0.03
            if rng.random()<p: A[a,b]=A[b,a]=1
    deg=A.sum(1); E=deg.sum()/2
    if E==0: continue
    piece=rng.choice([-1,1],(k,j)); G=np.array([(1 if sides[x] else -1)*piece[x//n_per] for x in range(n)]).astype(float)
    flip=rng.random(G.shape)<rng.choice([0,0.05,0.2]); G[flip]*=-1
    dh=np.where(deg>0,deg**-0.5,0); Nm=dh[:,None]*A*dh[None,:]; ev=np.linalg.eigvalsh(np.eye(n)+Nm)
    Eflip=sum(((G[a]+G[b])**2).sum() for a in range(n) for b in range(a+1,n) if A[a,b])
    Cd=(G*deg[:,None]).T@G/(2*E)
    for delta in (0.05,0.2,0.5,1.0):
        r=int((ev<=delta+1e-12).sum()); tau=Eflip/(2*E*j*delta)
        if r==0: continue
        lhs=np.linalg.norm(Cd)/j; rhs=(1-tau)/np.sqrt(r)-2*np.sqrt(tau)-tau
        worst=min(worst,lhs-rhs)
        assert lhs>=rhs-1e-9,(lhs,rhs,r,tau)
print("Lemma 1.1 sanity: no violation; min slack",worst)
