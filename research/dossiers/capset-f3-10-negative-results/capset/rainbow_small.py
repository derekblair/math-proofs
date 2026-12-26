# [HP] Enumerate all rainbow carrier systems in F3^2 (exhaustive) and evaluate against all affine functionals of a source cap.
import itertools, numpy as np, csv, sys
def lines(K):
    pts=list(itertools.product(range(3),repeat=K)); idx={p:i for i,p in enumerate(pts)}; L=set()
    for a in range(len(pts)):
        for b in range(a+1,len(pts)):
            c=idx[tuple((-pts[a][k]-pts[b][k])%3 for k in range(K))]
            if c>b: L.add((a,b,c))
    return pts,sorted(L)
pts,L=lines(2)
systems=set()
for lab in itertools.product(range(4),repeat=9):   # 3 = unlabelled
    ok=True
    for a,b,c in L:
        if lab[a]<3 and lab[b]<3 and lab[c]<3 and len({lab[a],lab[b],lab[c]})!=3: ok=False;break
    if ok: systems.add(tuple(sorted([sum(1 for x in lab if x==f) for f in range(3)],reverse=True)))
# keep pareto-maximal size vectors (labels are interchangeable, so sorted vectors suffice when weights sorted too)
P=[s for s in systems if not any(t!=s and all(t[i]>=s[i] for i in range(3)) for t in systems)]
print('F3^2 pareto size vectors (sorted):',sorted(P))
def best(wsorted):  # weights sorted desc; assign largest class to largest weight
    return max(sum(a*b for a,b in zip(s,wsorted)) for s in P)
def load(p): return np.array([[int(v) for v in r] for r in list(csv.reader(open(p)))[1:]])%3
for name,p,target in [('1104','../refs/capset-constructions/data/cap1104.csv',2432)]:
    A=load(p); n=A.shape[1]; bestv=(0,None)
    for f in itertools.product(range(3),repeat=n):
        if not any(f): continue
        vals=(A@np.array(f))%3; sec=sorted([int((vals==a).sum()) for a in range(3)],reverse=True)
        v=best(sec)
        if v>bestv[0]: bestv=(v,f,sec)
    print(name,'K=2 -> dim',n+1,'best',bestv,'target >',target)
