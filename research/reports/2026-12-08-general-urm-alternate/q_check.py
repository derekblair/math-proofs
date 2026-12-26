# Quagmire independent check of _360 lemma 2 (exterior-first intro normalization) and
# lemma 4 (sequential join replacement). Own code, written from the _360 text only.
import random, sys
def anc(F,x):
    out=[]; p=F[x][0]
    while p is not None: out.append(p); p=F[p][0]
    return out
def Rrel(F,K):
    rel={}
    for y in K:
        c=y; p=F[y][0]
        while p is not None:
            if p in K: rel[(p,y)]=F[c][1]
            c=p; p=F[p][0]
    return rel
def restrict(F,K):
    T={}
    for k in K:
        c=k; p=F[k][0]
        while p is not None and p not in K: c=p; p=F[p][0]
        T[k]=(p, F[c][1] if p is not None else None)
    return T
def children(F):
    ch={u:[] for u in F}
    for u,(p,b) in F.items():
        if p is not None: ch[p].append(u)
    return ch
def retained(F,marks):
    cl=set()
    for m in marks:
        if m in F: cl.add(m); cl.update(anc(F,m))
    ch=children(F)
    return set(m for m in marks if m in F)|{u for u in cl if sum(1 for c in ch[u] if c in cl)>=2}, cl
def compress(F,marks):
    r,_=retained(F,marks); return restrict(F,r)
def randforest(nodes):
    F={}; order=nodes[:]; random.shuffle(order); placed=[]
    for u in order:
        if placed and random.random()<0.85:
            p=random.choice(placed); F[u]=(p,random.randint(0,1))
        else: F[u]=(None,None)
        placed.append(u)
    return F
def glue(Xfull,Yfull,marks,H,first):
    """Expand H (forest on retX∪retY) with private chains/off-closure of X and Y.
    first = which part's chain goes on top when both share an insertion edge."""
    G=dict(H)
    parts={'X':Xfull,'Y':Yfull}
    chains={}
    info={}
    for nm,Fu in parts.items():
        ret,cl=retained(Fu,marks); info[nm]=(ret,cl)
        for q in ret:
            ch=[]; p=Fu[q][0]
            while p is not None and p not in ret: ch.append(p); p=Fu[p][0]
            chains.setdefault(q,{})[nm]=ch[::-1]   # top..bottom
    for q,d in chains.items():
        seq=[]
        for nm in ([first]+[n for n in parts if n!=first]):
            for u in d.get(nm,[]): seq.append((u,nm))
        if not seq: continue
        hp,hb=G[q]
        prev,pb=hp,hb
        for u,nm in seq:
            G[u]=(prev,pb)
            Fu=parts[nm]
            # bit from u toward q in its own full forest
            c=q
            while Fu[c][0]!=u: c=Fu[c][0]
            pb=Fu[c][1]; prev=u
        G[q]=(prev,pb)
    for nm,Fu in parts.items():
        ret,cl=info[nm]
        for w in Fu:
            if w not in cl and w not in G: pass
        # attach off-closure in topological order
        todo=[w for w in Fu if w not in cl]
        todo.sort(key=lambda w: len(anc(Fu,w)))
        for w in todo: G[w]=Fu[w]
    return G
def same_rel(F,Fpart,K):
    return Rrel(F,K)==Rrel(Fpart,K)
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
stats=dict(l2_forests=0,l2_intro=0,l2_fail=0,l2_rel_fail=0,opp_fail=0,l4=0,l4_fail=0)
for it in range(20000):
    nm=random.randint(0,4); na=random.randint(0,7); nc=random.randint(1,7)
    M=['m%d'%i for i in range(nm)]; A=['a%d'%i for i in range(na)]; C=['c%d'%i for i in range(nc)]
    F=randforest(M+A+C)
    Af=restrict(F,set(A+M)); Cf=restrict(F,set(C+M))
    rA,_=retained(Af,M); rC,_=retained(Cf,M)
    H=restrict(F,rA|rC)
    for first,tag in (('Y','ext'),('X','opp')):
        G=glue(Af,Cf,M,H,first)
        assert set(G)==set(F)
        if tag=='ext':
            stats['l2_forests']+=1
            if not(same_rel(G,Af,set(A+M)) and same_rel(G,Cf,set(C+M))): stats['l2_rel_fail']+=1
        for v in C:
            r,_=retained(restrict(G,set(A+M+[v])),M+[v])
            bad=bool(r-(rA|{v}))
            if tag=='ext':
                stats['l2_intro']+=1; stats['l2_fail']+=bad
                # raw insertion check: restriction to rA∪{v} restricts back to compressed A
                T=restrict(G,rA|{v}); assert restrict(T,rA)==restrict(Af,rA)
            else: stats['opp_fail']+=bad
    # lemma 4: sequential replacement at a join. interior1=A, interior2=split of C, outside=rest
    if nc>=2:
        I2=C[:nc//2]; O=C[nc//2:]
        I1f=restrict(F,set(A+M)); T1=compress(I1f,M); r1=set(T1)
        # random alternative child-1 interior with identical compressed state (same fork names)
        newp=['n%d'%i for i in range(random.randint(0,6))]
        G1=dict(T1); ch_nodes=list(r1)
        for u in newp:   # random chain insertions / off-closure hangs, keeping compression fixed
            q=random.choice(ch_nodes) if ch_nodes and random.random()<0.5 else None
            if q is not None and random.random()<0.5:
                hp,hb=G1[q]; G1[u]=(hp,hb); G1[q]=(u,random.randint(0,1))  # chain node above q
            else:
                host=random.choice(list(G1)) if G1 and random.random()<0.8 else None
                G1[u]=(host,random.randint(0,1) if host else None)
        if compress(G1,M)!=T1: continue   # off-closure hang must not create forks (it cannot) / skip rare
        ext1=set(I2+O+M); E1=restrict(F,ext1); rE1,_=retained(E1,M)
        F1=glue(G1,E1,M,restrict(F,r1|rE1),'Y')
        I2f=restrict(F1,set(I2+M)); T2=compress(I2f,M); r2=set(T2)
        newq=['p%d'%i for i in range(random.randint(0,6))]
        G2=dict(T2)
        for u in newq:
            host=random.choice(list(G2)) if G2 and random.random()<0.8 else None
            G2[u]=(host,random.randint(0,1) if host else None)
        if compress(G2,M)!=T2: continue
        ext2=set(A and [])|set(newp)|set(r1)|set(O)|set(M); ext2=set(G1)|set(O)|set(M)
        E2=restrict(F1,ext2); rE2,_=retained(E2,M)
        F2=glue(G2,E2,M,restrict(F1,r2|rE2),'Y')
        stats['l4']+=1
        ok = same_rel(F2,G1,set(G1)) and same_rel(F2,G2,set(G2)) and same_rel(F2,F,set(O+M))
        # parent compressed state on interior union equals the original one
        Hj=restrict(F2,set(T1)|set(T2))
        ok = ok and restrict(Hj,set(T1))==T1 and restrict(Hj,set(T2))==compress(G2,M)
        ok = ok and compress(Hj,M)==compress(restrict(F2,set(G1)|set(G2)),M)
        stats['l4_fail']+= (not ok)
print(stats)
