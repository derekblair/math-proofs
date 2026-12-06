import random,itertools,collections,sys
from sampler_g import sample
rng=random.Random(int(sys.argv[1])); st=collections.Counter()
for it in range(int(sys.argv[2])):
    nu=7
    pairs=list(itertools.combinations(range(nu),2))
    # random F with moderately many non-edges
    F=[p for p in pairs if rng.random()<rng.choice([0.4,0.6,0.8])]
    D=rng.choice([6,7,8,10])
    I=sample(F,[],0,rng.randint(8,16),D,rng,steps=300,nu=nu,pc_in=0.0)
    if I is None: continue
    if I.real_check()!='ok': st['badgen']+=1; continue
    st['g']+=1
    n=I.nvec(); adj=I.adj
    Fs={tuple(sorted(p)) for p in F}
    for (x,y) in Fs:
        common=len([w for w in adj[x]&adj[y] if w>=nu])
        A=len([a for a in range(nu,I.n) if (min(x,a),a) in I.C and a not in adj[y]])
        B=len([b for b in range(nu,I.n) if (min(y,b),b) in I.C and b not in adj[x]])
        st['SLpairs']+=1
        if min(A,B)>2: st['SL_VIOLATION']+=1
        if common<min(n[x],n[y])-2: st['r_VIOLATION']+=1
        if min(n[x],n[y])>=4: st['nontrivial']+=1
    # K4P premises: K4 {x,y,z,w} in G[U], v nonadjacent to all four, R_t=N_ext(t)&N_ext(v) sizes>=3, sum > |N_ext(v)|
    for K in itertools.combinations(range(nu),4):
        if not all(b in adj[a] for a,b in itertools.combinations(K,2)): continue
        for v in range(nu):
            if v in K or any(v in adj[k] for k in K): continue
            Nv={w for w in adj[v] if w>=nu}
            R=[len({w for w in adj[k] if w>=nu}&Nv) for k in K]
            st['K4P_configs']+=1
            if min(R)>=3 and sum(R)>len(Nv): st['K4P_PREMISE_HOLDS(violation)']+=1
print(dict(st))
