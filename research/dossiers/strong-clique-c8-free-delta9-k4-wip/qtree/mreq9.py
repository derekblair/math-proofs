import itertools, networkx as nx
atlas=nx.graph_atlas_g(); REPS=[sorted([min(a,b),max(a,b)] for a,b in g.edges()) for g in atlas if g.number_of_nodes()==4]
def isF(F,x,y): return any((a==x and b==y) or (a==y and b==x) for a,b in F)
def dF(F,x): return sum(1 for a,b in F if a==x or b==x)
def capU(F,x): return 9-max(0,3-dF(F,x))
def cSL(F,m,x,y): return max(0,min(m[x],m[y])-2) if isF(F,x,y) else 0
def rB(F,m,x,y):
    best=cSL(F,m,x,y)
    for v in range(4):
        if v!=x and v!=y and isF(F,x,v) and isF(F,y,v): best=max(best,max(0,cSL(F,m,x,v)+cSL(F,m,y,v)-capU(F,v)))
    return best
ORD=[[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1]]
def closesU(F,m):
    for o in ORD:
        rs=sorted(rB(F,m,o[i],o[(i+1)%4]) for i in range(4))
        if all(rs[i]>=i+1 for i in range(4)): return True
    return False
def box(c,need):
    return [[a,b,d,need-a-b-d] for a in range(c[0]+1) for b in range(c[1]+1) for d in range(c[2]+1) if a+b+d<=need and need-a-b-d<=c[3]]
F=REPS
print('REPS',REPS)
for E in range(0,18):
    mins=[];tot=0
    for F in REPS:
        need=37+len(F)-E; cap=[capU(F,x) for x in range(4)]
        R=[m for m in box(cap,need) if not closesU(F,m)]
        tot+=len(R)
        if R: mins.append(min(max(m) for m in R))
    print(E,'resid',tot,'MREQ',min(mins) if mins else None)
