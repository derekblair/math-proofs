# generalized-|U| version of model.py
import itertools
def hall(vals):
    vals=sorted(vals); return all(v>=i+1 for i,v in enumerate(vals))
def setup(F,m,D=10,nu=4):
    pairs=[(a,b) for a in range(nu) for b in range(a+1,nu)]
    Fs={tuple(sorted(p)) for p in F}
    adj=[[False]*nu for _ in range(nu)]
    for a,b in pairs:
        if (a,b) not in Fs: adj[a][b]=adj[b][a]=True
    deg=[sum(adj[x]) for x in range(nu)]
    cap=[D-d for d in deg]
    c=[[0]*nu for _ in range(nu)]
    for a,b in Fs: c[a][b]=c[b][a]=max(0,min(m[a],m[b])-2)
    r=[[c[x][y] for y in range(nu)] for x in range(nu)]
    for x,y in pairs:
        for v in range(nu):
            if v in (x,y): continue
            if (min(x,v),max(x,v)) in Fs and (min(y,v),max(y,v)) in Fs:
                val=c[x][v]+c[y][v]-cap[v]
                if val>r[x][y]: r[x][y]=r[y][x]=val
    return dict(adj=adj,cap=cap,r=r,Fs=Fs,deg=deg,nu=nu)
def pathok_table(S):
    nu=S['nu']; adj=S['adj']; r=S['r']
    PO=[[[[False]*10 for _ in range(10)] for _ in range(nu)] for _ in range(nu)]
    for v in range(nu):
        for s in range(10): PO[v][v][1][s]=True
        for u in range(nu):
            if u==v: continue
            others=[x for x in range(nu) if x not in (u,v)]
            for k in range(2,nu+1):
                for mid in itertools.permutations(others,k-2):
                    seq=(v,)+mid+(u,); steps=list(zip(seq,seq[1:]))
                    for choice in itertools.product([0,1],repeat=len(steps)):
                        ok=True;conn=[]
                        for (p,q),ch in zip(steps,choice):
                            if ch==0 and not adj[p][q]: ok=False;break
                            if ch==1: conn.append(r[p][q])
                        if not ok: continue
                        L=k+len(conn)
                        if L>=10: continue
                        for s in range(10):
                            if hall([x-s for x in conn]): PO[v][u][L][s]=True
    return PO
def cycle_closed(S):
    """closed cycle entirely in U of total length 8 (U vertices + connectors), connectors Hall (slack 0)"""
    nu=S['nu']; adj=S['adj']; r=S['r']
    for k in range(3,nu+1):
        for sub in itertools.combinations(range(nu),k):
            first=sub[0]
            for perm in itertools.permutations(sub[1:]):
                if perm[0]>perm[-1]: continue
                seq=(first,)+perm
                steps=[(seq[i],seq[(i+1)%k]) for i in range(k)]
                for choice in itertools.product([0,1],repeat=k):
                    ok=True;conn=[]
                    for (p,q),ch in zip(steps,choice):
                        if ch==0 and not adj[p][q]: ok=False;break
                        if ch==1: conn.append(r[p][q])
                    if not ok or k+len(conn)!=8: continue
                    if hall(conn): return True
    return False
