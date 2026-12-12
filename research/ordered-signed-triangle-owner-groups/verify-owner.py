from bisect import bisect_left
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from verify import matmul, transpose, invert, brute, final_matrix

def Edge(u,v): return min(u,v),max(u,v)

def specialized(a, E, owner, rank, rho, block, lex):
    n=len(a); b=final_matrix(a,E)
    D=[[b[u][w]-a[u][w] if u!=w and owner[Edge(u,w)]==u else 0
        for w in range(n)] for u in range(n)]
    DT=transpose(D)
    C=[[a[u][w]+(DT[u][w] if rank[w]<rank[u] else 0) for w in range(n)] for u in range(n)]
    def low(M, owners): return [[x if rank[w]<rank[u] else 0 for w,x in enumerate(r)]
                                  for u,r in zip(owners,M)]
    P,Q,R=matmul(C,a),matmul(C,DT),matmul(low(C,range(n)),D)
    oriented=[(owner[u,v],v if owner[u,v]==u else u,d) for u,v,d in E]
    if lex:
        assert all((rank[u],rho[v])<=(rank[x],rho[y])
                   for (u,v,_),(x,y,_) in zip(oriented,oriented[1:]))
        def upper(M): return [[v if rho[w]<rho[z] else 0 for z,v in enumerate(r)]
                                for w,r in enumerate(M)]
        F,G,H=matmul(D,upper(a)),matmul(D,upper(DT)),matmul(low(D,range(n)),upper(D))
        return [d*(P[u][v]+Q[u][v]*(rank[v]<rank[u])+R[u][v]
                     +F[u][v]+G[u][v]*(rank[v]<rank[u])+H[u][v]) for u,v,d in oriented]
    assert all(rank[u]<=rank[x] for (u,_,_),(x,_,_) in zip(oriented,oriented[1:]))
    U=[]; who=[]; qs=[]; at=None
    for i,(u,v,d) in enumerate(oriented):
        if u!=at: at=u; work=[0]*n; loc=0; start=i; j=None
        if loc and loc%block==0:
            j=len(U); who.append(u); U.append(work.copy()); start=i
        qs.append((j,start)); loc+=1; work[v]+=d
    F,G,H=matmul(U,a),matmul(U,DT),matmul(low(U,who),D)
    out=[]
    for i,((u,v,d),(j,start)) in enumerate(zip(oriented,qs)):
        s=P[u][v]+Q[u][v]*(rank[v]<rank[u])+R[u][v]
        if j is not None: s+=F[j][v]+G[j][v]*(rank[v]<rank[u])+H[j][v]
        for _,w,e in oriented[start:i]:
            s+=e*(a[w][v]+DT[w][v]*(rank[v]<rank[u])+D[w][v]*(rank[w]<rank[u]))
        out.append(d*s)
    return out

def adaptive(a,E,owner,rank,rho,B,lex):
    def key(e):
        u=owner[e]; v=e[1] if u==e[0] else e[0]
        return (rank[u],rho[v]) if lex else rank[u]
    P=[key((u,v)) for u,v,_ in E]
    order=sorted(range(len(E)),key=P.__getitem__)
    d=[0]*len(E)
    for i,x in zip(order,specialized(a,[E[j] for j in order],owner,rank,rho,B,lex)): d[i]=x
    times={}; incid=[[] for _ in a]
    for i,(u,v,e) in enumerate(E):
        incid[u].append(i); incid[v].append(i)
        ix,pre=times.setdefault((u,v),([], [a[u][v]]))
        ix.append(i);pre.append(pre[-1]+e)
    same=0; neg=0; pos=0
    for seq in incid:
        for j,i in invert(seq,P)[1]:
            g=tuple(sorted(set(E[i][:2])^set(E[j][:2])))
            k=key(g)
            if k>P[j]: w=a[g[0]][g[1]];pos+=1
            else:
                ids,pre=times.get(g,([],[a[g[0]][g[1]]]))
                w=pre[bisect_left(ids,j if k==P[j] else i)]
                if k==P[j]: same+=1
                else: neg+=1
            p=E[j][2]*E[i][2]*w
            d[j]-=p;d[i]+=p
    return d,(same,neg,pos)

def main():
    pairs=list(combinations(range(3),2))
    a=[[0,1,2],[1,0,3],[2,3,0]]
    totals=[0]*3; cases=0
    for owners in product(*pairs):
        o=dict(zip(pairs,owners))
        for inds in product(range(3),repeat=5):
            E=[(*pairs[i],j-2) for j,i in enumerate(inds)]
            b=brute(a,E)
            for lex in [False,True]:
                z,st=adaptive(a,E,o,[2,1,0],[1,2,0],1+cases%3,lex)
                assert z==b
                totals=[x+y for x,y in zip(totals,st)]
            cases+=1
    assert cases==1944 and min(totals)>0
    rng=Random(0xAE442); rnd=330
    for rep in range(rnd):
        n=rng.randrange(3,11); pairs=list(combinations(range(n),2))
        a=[[0]*n for _ in range(n)]
        o={e:rng.choice(e) for e in pairs}
        for u,v in pairs:a[u][v]=a[v][u]=F(rng.randrange(-3,4),rng.randrange(1,5))
        x=list(range(n));y=x.copy();rng.shuffle(x);rng.shuffle(y)
        E=[(*rng.choice(pairs),F(rng.randrange(-5,6),rng.randrange(1,5)))
           for _ in range(rng.randrange(0,48))]
        b=brute(a,E)
        assert all(adaptive(a,E,o,x,y,1+rng.randrange(7),lex)[0]==b for lex in [False,True])
    # Third-edge owner key equals earlier crossed event's key, with
    # a third-edge edit both before and AFTER that event.
    o={(0,1):1,(0,2):0,(1,2):1}
    E=[(0,1,4),(1,2,5),(0,1,15),(0,2,8)]
    d,stats=adaptive(a=[[0,1,2],[1,0,3],[2,3,0]],E=E,owner=o,rank=[0,1,2],rho=[0,1,2],B=1,lex=False)
    assert d==brute([[0,1,2],[1,0,3],[2,3,0]],E) and stats[0]>0
    print(f"PASS arbitrary owners: {cases} exhaustive histories and {rnd} rational histories; crossed third-key equality, earlier, later {totals}")
if __name__=='__main__':main()
