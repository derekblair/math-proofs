# [HP] disjoint union (red) of Kuznetsov's 333-vertex (6,13) circulant H and a red K5: no red K6, alpha = 12+1 = 13 -> (6,14)-graph on 338 vertices.
from circ import circ,write,comp
D0=[int(x) for x in open('../runs/seed_6_13_333.txt').read().split()]
H=circ(333,D0); n=338
M=[[0]*n for _ in range(n)]
for i in range(333):
    for j in range(333): M[i][j]=H[i][j]
for i in range(333,338):
    for j in range(333,338):
        if i!=j: M[i][j]=1
write(M,'../runs/u614_338_red.txt'); write(comp(M),'../runs/u614_338_blue.txt')
