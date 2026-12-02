from geom import *
from glue_quick import extend
T=(7,10,5); R=[(0,1,2)]*2
G,F,C=patch(R,{(1,i):d-2 for i,d in enumerate(T)},{0},T)
u=C[0]; v,=(F[0]&F[1])-{u}; a,=(F[0]&F[2])-{u}
b,=(G[v]&F[0])-{u}
assert len({u,v,a,b})==4 and b not in F[1]|F[2]
M=(1<<a)|(1<<b)
K=defaultdict(Counter); S=Counter()
def post(G,F,M,options,t):
 if not options:S['survive']+=1;return
 i,j,c=options[0]
 if any(c in F[z] for z in F if z not in (i,j)):return
 extend(G,F,M,5,1,(i,j),tuple(z for z in F if z not in (i,j)),c,K[t],
        lambda H,J,N,E:post(H,J,N,options[1:],t+1))
if not any(target(d,(x&M).bit_count()) for x,d in cycles(G)):
 post(G,F,M,[(0,1,v),(0,2,a),(0,3,b)],1)
print(dict(K),S)
assert set(K)=={1} and K[1]['extension','tested']==3 and not S
