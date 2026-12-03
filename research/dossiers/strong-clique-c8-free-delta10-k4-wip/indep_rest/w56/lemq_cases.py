import itertools, sys
V=range(5)
allp=list(itertools.combinations(V,2))
def types():
    seen={}
    for k in range(3):
        for miss in itertools.combinations(allp,k):
            D=frozenset(p for p in allp if p not in miss)
            # canonical
            best=min(tuple(sorted(tuple(sorted((pm[a],pm[b]))) for a,b in miss)) for pm in itertools.permutations(V))
            seen.setdefault(best,D)
    return list(seen.values())
def tables(D):
    adj=lambda a,b:(min(a,b),max(a,b)) in D
    def paths(L):
        T=[[False]*5 for _ in V]
        for seq in itertools.permutations(V,L):
            if all(adj(seq[i],seq[i+1]) for i in range(L-1)): T[seq[0]][seq[-1]]=True
        return T
    return paths(5),paths(4),paths(3)
def covers(D):
    out=set()
    for m in range(32):
        if all((m>>a&1) or (m>>b&1) for a,b in D): out.add(m)
    return out
def bits(m): return [i for i in V if m>>i&1]
def exists(T,S,Tm):
    return any(p!=q and T[p][q] for p in bits(S) for q in bits(Tm))
tot=0; fails=0
for D in types():
    H5,P4,P3=tables(D); cov=covers(D)
    assert min(bin(m).count("1") for m in cov)>=3
    pc=[bin(m).count('1') for m in range(32)]
    # scenario list: (e) both empty
    cases=0
    for Ax in range(32):
        for Az in range(32):
            # (e)
            if pc[Ax]>=3 and pc[Az]>=3:
                cases+=1
                if not exists(H5,Ax,Az): fails+=1; print("FAIL e",sorted(D),Ax,Az)
            # (a) W(x)=empty, W(z)={c}
            if pc[Ax]>=3:
                for B in range(32):
                    if (Az|B) not in cov: continue
                    cases+=1
                    ok=exists(P4,Ax,B) or exists(H5,Ax,Az)   # x-y-z-c (j=4) or x-y-z (j=3)
                    # note j=3 closing needs both covers>=3 / sizes; check actual sizes
                    ok = exists(P4,Ax,B) or (pc[Az]>=3 and exists(H5,Ax,Az))
                    if not ok: fails+=1; print("FAIL a",sorted(D),Ax,Az,B)
            # (d) symmetric handled by symmetry of roles (swap x,z) -> same condition set; skip
            if True:
                for Na in range(32):
                    if (Ax|Na) not in cov: continue
                    # (c) shared a (needs |A|>=2)
                    if (Az|Na) in cov and pc[Ax]>=2 and pc[Az]>=2:
                        cases+=1
                        ok = exists(P4,Na,Az) or exists(P4,Ax,Na) or (pc[Ax]>=3 and pc[Az]>=3 and exists(H5,Ax,Az))
                        if not ok: fails+=1; print("FAIL c",sorted(D),Ax,Az,Na)
                    # (b) a != c
                    for Nc in range(32):
                        if (Az|Nc) not in cov: continue
                        cases+=1
                        ok = exists(P3,Na,Nc) or exists(P4,Na,Az) or exists(P4,Ax,Nc) or (pc[Ax]>=3 and pc[Az]>=3 and exists(H5,Ax,Az))
                        if not ok: fails+=1; print("FAIL b",sorted(D),Ax,Az,Na,Nc)
    print("D missing",[p for p in allp if p not in D],"cases",cases,"fails",fails)
print("TOTAL fails",fails)
