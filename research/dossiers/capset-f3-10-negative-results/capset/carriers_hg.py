# [HP] write hypergraph for carrier systems in F3^K with label weights (w0 for centre label 0, w1..w4); vertex id = z*5+f
import sys, itertools
K=int(sys.argv[1]); W=list(map(int,sys.argv[2].split(','))); out=sys.argv[3]
pts=list(itertools.product(range(3),repeat=K)); idx={p:i for i,p in enumerate(pts)}; N=len(pts)
def allowed(t):
    s=sorted(t)
    if s[0]==0: return s[1]==s[2] and s[1]!=0
    return len(set(s))==3
forb=[t for t in itertools.product(range(5),repeat=3) if not allowed(t)]
E=[]
for z in range(N):
    for f,g in itertools.combinations(range(5),2): E.append((z*5+f,z*5+g))
for a in range(N):
    for b in range(a+1,N):
        c=idx[tuple((-pts[a][k]-pts[b][k])%3 for k in range(K))]
        if c>b:
            for (f,g,h) in forb: E.append((a*5+f,b*5+g,c*5+h))
with open(out,'w') as fo:
    fo.write(f"{N*5} {len(E)}\n"); fo.write(' '.join(str(W[v%5]) for v in range(N*5))+'\n')
    for e in E: fo.write(f"{len(e)} "+' '.join(map(str,e))+'\n')
print('wrote',out,N*5,len(E))
