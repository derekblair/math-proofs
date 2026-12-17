# [HP] Xu-Shao-Radziszowski (SIAM J. Discrete Math. 25 (2011), Theorem 3, special case H = M = K_{k-1}, W1|W2 = K2|K_{k-3})
# applied to Kuznetsov's public 333-vertex (6,13)-graph G (arXiv:1505.07186). Output: (6,14)-graph F on 333+5+5 = 343 vertices.
import sys
from circ import circ, write, comp
D0=[int(x) for x in open('../runs/seed_6_13_333.txt').read().split()]
G=circ(333,D0); p=333; k=6; m=k-1
U=[int(x) for x in sys.argv[1].split(',')]          # a K5 in G (u_1..u_5)
assert len(U)==m and all(G[a][b] for a in U for b in U if a!=b)
n=p+m+m; F=[[0]*n for _ in range(n)]
def e(a,b): F[a][b]=F[b][a]=1
uidx=list(range(p)); V=[p+i for i in range(m)]; Wv=[p+m+i for i in range(m)]
for a in range(p):
    for b in range(a+1,p):
        if G[a][b]: e(a,b)                                  # E(G)
for i in range(m):
    for j in range(i+1,m): e(V[i],V[j])                     # E(H), H = K5
W1=[0,1]; W2=[2,3,4]
for Wi in (W1,W2):
    for a in Wi:
        for b in Wi:
            if a<b: e(Wv[a],Wv[b])                          # M[W1], M[W2]; no W1-W2 edges
for i in range(m):
    for j in range(p):
        if j!=U[i] and G[U[i]][j]: e(Wv[i],j)                # w_i ~ u_j iff u_i ~ u_j in G
    for j in range(m):
        if j!=i: e(Wv[i],V[j])                              # w_i ~ v_j iff v_i ~ v_j in H (H complete)
    e(U[i],V[i])                                            # matching u_i - v_i
write(F,'../runs/xsr614_343_red.txt'); write(comp(F),'../runs/xsr614_343_blue.txt'); print('wrote n=',n)
