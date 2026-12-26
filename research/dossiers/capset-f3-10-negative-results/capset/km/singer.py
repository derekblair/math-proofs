# [HP] Kramer-Mesner style search for caps in PG(n-1,3) invariant under a subgroup of the Singer cycle.
# Points of PG(n-1,3) = Z_N, N=(3^n-1)/2, point k <-> alpha^k (alpha primitive in GF(3^n)); alpha^N = -1.
# Line through p,q: {p, q, p+Zp(q-p), p+Zp(q-p+N)} where Zp(t) = log(1+alpha^t) mod N.
# Orbits of the order-d subgroup <N/d>: residues mod M=N/d. Writes hypergraph for hg_ils (weights d; invalid orbits weight 0).
import sys, numpy as np, itertools
n=int(sys.argv[1]); d=int(sys.argv[2]); out=sys.argv[3]
Q=3**n; N=(Q-1)//2
def mulx(v,poly):  # v as list of n coeffs (low first); multiply by x mod poly (monic, poly[i] coeff of x^i, i<n)
    top=v[-1]; w=[0]+v[:-1]
    return [ (w[i]-top*poly[i])%3 for i in range(n)]
def find_prim():
    for c in itertools.product(range(3),repeat=n):
        if c[0]==0: continue
        poly=list(c); v=[1]+[0]*(n-1); seen_one_at=None
        # order of x must be Q-1: check x^((Q-1)/p) != 1 for primes p | Q-1 by brute stepping (Q<=3^12 fine)
        cur=v[:]; ok=True; k=0
        for k in range(1,Q):
            cur=mulx(cur,poly)
            if cur==v: break
        if k==Q-1: return poly
poly=find_prim()
# log table
logt=np.full(Q,-1,dtype=np.int64); cur=[1]+[0]*(n-1); vec=np.zeros((Q-1,n),dtype=np.int64)
for k in range(Q-1):
    vec[k]=cur; idx=sum(cur[i]*3**i for i in range(n)); logt[idx]=k; cur=mulx(cur,poly)
w=3**np.arange(n)
one=np.zeros(n,dtype=np.int64); one[0]=1
S=(vec+one)%3; Si=S@w
Z=np.where(Si==0,-1,logt[Si])           # log(1+alpha^t), -1 if 1+alpha^t = 0 (t = N)
Zp=np.where(Z>=0,Z%N,-1)
M=N//d
assert N%d==0
print('n',n,'N',N,'d',d,'M',M,flush=True)
# triples through rep a (0..M-1), q over all points != a
edges=set(); bad=set()
t=np.arange(1,N)  # q-a
for a in range(M):
    q=(a+t)%N; r1=(a+Zp[t])%N; r2=(a+Zp[(t+N)%(2*N)])%N
    pts4=np.stack([np.full_like(q,a),q,r1,r2],1)%M
    for comb in ((0,1,2),(0,1,3),(0,2,3)):
        tri=np.sort(pts4[:,comb],axis=1)
        for x,y,z in set(map(tuple,tri.tolist())):
            if x==y==z: bad.add(x)
            elif x==y: edges.add((x,z))
            elif y==z: edges.add((x,y))
            else: edges.add((x,y,z))
edges=[e for e in edges if not (set(e)&bad)]
with open(out,'w') as f:
    f.write(f"{M} {len(edges)}\n"+' '.join('0' if v in bad else str(d) for v in range(M))+'\n')
    for e in edges: f.write(f"{len(e)} "+' '.join(map(str,e))+'\n')
np.save(out+'.zp.npy',Zp)
print('valid orbits',M-len(bad),'edges',len(edges),flush=True)
