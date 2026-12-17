# [HP] Rainbow carrier systems ("coordinate substitution", Holden's Phi generalised): labels 0,1,2 on points of F3^K.
# Rule: X_0,X_1,X_2 caps and every line of F3^K inside X_0 u X_1 u X_2 is rainbow (one point of each label).
# Given a cap S in F3^n and a coordinate (or affine functional) alpha with sections S_0,S_1,S_2, the set
# {(a, y) : (alpha,y) in S, a in X_alpha} is a cap in F3^(n-1+K) of size sum |X_a| |S_a|.  vertex id = z*3+label.
import sys, itertools
K=int(sys.argv[1]); W=list(map(int,sys.argv[2].split(','))); out=sys.argv[3]
pts=list(itertools.product(range(3),repeat=K)); idx={p:i for i,p in enumerate(pts)}; N=len(pts)
E=[]
for z in range(N):
    for f,g in itertools.combinations(range(3),2): E.append((z*3+f,z*3+g))
for a in range(N):
    for b in range(a+1,N):
        c=idx[tuple((-pts[a][k]-pts[b][k])%3 for k in range(K))]
        if c>b:
            for t in itertools.product(range(3),repeat=3):
                if len(set(t))!=3: E.append((a*3+t[0],b*3+t[1],c*3+t[2]))
with open(out,'w') as fo:
    fo.write(f"{N*3} {len(E)}\n"); fo.write(' '.join(str(W[v%3]) for v in range(N*3))+'\n')
    for e in E: fo.write(f"{len(e)} "+' '.join(map(str,e))+'\n')
print('wrote',out,N*3,len(E))
