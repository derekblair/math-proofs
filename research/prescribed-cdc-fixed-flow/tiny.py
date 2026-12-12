from boundary import *
from collections import deque
def basis(E):
    V=sorted(set(sum(E,())))
    tree=[];adj={v:[]for v in V}
    for i,(a,b) in enumerate(E):
        pred={a:None};Q=[a]
        for x in Q:
            for y,j in adj[x]:
                if y not in pred:pred[y]=(x,j);Q.append(y)
        if b not in pred:
            tree.append(i);adj[a].append((b,i));adj[b].append((a,i))
        else:
            c=[i]
            while b!=a:b,j=pred[b];c.append(j)
            yield c
def finite_flows(E):
    B=list(basis(E))
    for vals in product(range(8),repeat=len(B)):
        out=[0]*len(E)
        for c,x in zip(B,vals):
            for i in c:out[i]^=x
        if all(out):yield out
def path_obstruction(E,S,phi):
    V=sorted(set(sum(E,())))
    H=[i for i in range(len(E))if i not in S]
    inc={v:[i for i,r in enumerate(E)if v in r]for v in V}
    L=[v for v in V if len(set(inc[v])&S)==2]
    norm={v:next(n for n in range(1,8)if all(not dot(n,phi[i])for i in inc[v]))for v in L}
    for h in range(1,8):
        for v in L:
            T={v:None};Q=[v]
            for a in Q:
                if a in L and (norm[v]==h)!=(norm[a]==h):
                    w=[]
                    while a!=v:a,i=T[a];w.append(i)
                    return h,w
                for i in inc[a]:
                    if i not in H or dot(h,phi[i]):continue
                    x=next(x for x in E[i]if x!=a)
                    if x not in T:T[x]=(a,i);Q.append(x)
    return None
def run(E,S):
    S={E.index(tuple(sorted((a,b))))for a,b in zip(S,S[1:]+S[:1])}
    for phi in finite_flows(E):
        P=path_obstruction(E,S,phi)
        if P is not None:
            h,Q=P
            assert solve(E,S,phi) is None
            print(E,sorted(S),phi,P,flush=True)
            return
    print('none',E,S,flush=True)
if __name__=='__main__':
    E=sorted([(0,1),(0,2),(1,2),(3,4),(3,5),(4,5),(0,3),(1,4),(2,5)])
    run(E,[0,1,2]);run(E,[0,1,4,3])
    E=[(i,j)for i in range(3)for j in range(3,6)]
    run(E,[0,3,1,4])
