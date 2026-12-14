# Recheck of PRIOR_WORK.md §4.4 item 4 (extensions of G_k to Δ = 2k-2+t). Independent of check_Hk.py.
import itertools, json
def base(k):
    U=[0,1]; W=list(range(2,2*k-2)); T=[2*k-2,2*k-1]; L=list(range(2*k,4*k-4)); E=set()
    for a,b in itertools.combinations(U+W,2):
        if {a,b}!={0,1}: E.add(frozenset((a,b)))
    for t in T: E|={frozenset((0,t)),frozenset((1,t))}
    for w,l in zip(W,L): E.add(frozenset((w,l)))
    return 4*k-4,E,W
def ext(k,t,variant):
    n,E,W=base(k); E=set(E)
    for _ in range(t):
        if variant=='twins': z=n; n+=1; E|={frozenset((0,z)),frozenset((1,z))}
        else: a=n; b=n+1; n+=2; E|={frozenset((0,a)),frozenset((1,b))}
        for w in W: E.add(frozenset((w,n))); n+=1
    return n,E
def adj(n,E):
    A=[set() for _ in range(n)]
    for e in E: a,b=tuple(e); A[a].add(b); A[b].add(a)
    return A
def has_cycle_len(A,L):
    for s in range(len(A)):
        st=[(s,[s])]
        while st:
            v,p=st.pop()
            if len(p)==L:
                if s in A[v]: return True
                continue
            for w in A[v]:
                if w>s and w not in p: st.append((w,p+[w]))
    return False
def strong(A,e,f):
    if e&f: return True
    return any(y in A[x] for x in e for y in f)
def clique_ok(A,E):
    E=list(E); return all(strong(A,E[i],E[j]) for i in range(len(E)) for j in range(i+1,len(E)))
res=[]
for k in (3,4,5):
    for t in (0,1,2):
        for var in (['twins'] if t==0 else ['twins','leaves_uv']):
            n,E=ext(k,t,var); A=adj(n,E); D=max(len(x) for x in A)
            r=dict(k=k,t=t,variant=var,n=n,Delta=D,edges=len(E),all_edges_strong_clique=clique_ok(A,E),C2k_free=not has_cycle_len(A,2*k),hairy_bound=(2*k-1)*(D-k+1))
            r['margin']=r['edges']-r['hairy_bound']; res.append(r); print(r)
json.dump(res,open('ext_check.json','w'),indent=1)
