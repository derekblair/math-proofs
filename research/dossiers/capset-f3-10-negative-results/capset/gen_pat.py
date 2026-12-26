# [HP] Generic "label-pattern" hypergraph on F3^K with t labels (labels disjoint): forbidden label multisets on lines
# (3 distinct collinear points). Complementary-rule product caps: carrier side forbids mono + set B, fiber side forbids mono + set A.
# usage: gen_pat.py K t w0,w1,.. "000,111,..." out
import sys, itertools
K=int(sys.argv[1]); t=int(sys.argv[2]); W=list(map(int,sys.argv[3].split(','))); forb={tuple(sorted(map(int,p))) for p in sys.argv[4].split(',')}; out=sys.argv[5]
pts=list(itertools.product(range(3),repeat=K)); idx={p:i for i,p in enumerate(pts)}; N=len(pts)
E=[]
for z in range(N):
    for f,g in itertools.combinations(range(t),2): E.append((z*t+f,z*t+g))
for a in range(N):
    for b in range(a+1,N):
        c=idx[tuple((-pts[a][k]-pts[b][k])%3 for k in range(K))]
        if c>b:
            for lab in itertools.product(range(t),repeat=3):
                if tuple(sorted(lab)) in forb: E.append((a*t+lab[0],b*t+lab[1],c*t+lab[2]))
with open(out,'w') as fo:
    fo.write(f"{N*t} {len(E)}\n"+' '.join(str(W[v%t]) for v in range(N*t))+'\n')
    for e in E: fo.write(f"{len(e)} "+' '.join(map(str,e))+'\n')
print('wrote',out,N*t,len(E))
