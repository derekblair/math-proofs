# independent model for (4,3) cell, written from PROOF_K4D10.md text only
import itertools, json
U=range(4)
PAIRS=[(a,b) for a in range(4) for b in range(a+1,4)]

def setup(F, m, D=10):
    """F: list of non-edges of G[U]; m: vector lower bounds on n_x. returns dict"""
    Fs={tuple(sorted(p)) for p in F}
    adj=[[False]*4 for _ in range(4)]
    for a,b in PAIRS:
        if (a,b) not in Fs: adj[a][b]=adj[b][a]=True
    deg=[sum(adj[x]) for x in range(4)]
    cap=[D-d for d in deg]
    # SL lower bounds for F-pairs
    c=[[0]*4 for _ in range(4)]
    for a,b in Fs:
        c[a][b]=c[b][a]=max(0,min(m[a],m[b])-2)
    r=[[0]*4 for _ in range(4)]
    for x in range(4):
        for y in range(4):
            if x!=y: r[x][y]=c[x][y]
    # triple pigeonhole: v with xv,yv in F
    for x,y in PAIRS:
        for v in range(4):
            if v in (x,y): continue
            if (min(x,v),max(x,v)) in Fs and (min(y,v),max(y,v)) in Fs:
                val=c[x][v]+c[y][v]-cap[v]
                if val>r[x][y]: r[x][y]=r[y][x]=val
    return dict(adj=adj,cap=cap,r=r,Fs=Fs,deg=deg)

def hall(vals):
    vals=sorted(vals)
    return all(v>=i+1 for i,v in enumerate(vals))

def pathok_table(S):
    """PO[v][u][L][s]: exists U-path v..u with L total vertices (U-vertices + connectors), connectors Hall-OK avoiding s outside vertices"""
    adj=S['adj']; r=S['r']
    PO=[[[[False]*10 for _ in range(10)] for _ in range(4)] for _ in range(4)]
    for v in range(4):
        for u in range(4):
            if v==u:
                for s in range(10): PO[v][u][1][s]=True
            others=[x for x in range(4) if x not in (u,v)]
            if v==u: continue
            for k in range(2,5):
                for mid in itertools.permutations(others,k-2):
                    seq=(v,)+mid+(u,)
                    steps=list(zip(seq,seq[1:]))
                    # each step: edge if adjacent (cost1), or connector (cost2). may use connector even if adjacent
                    for choice in itertools.product([0,1],repeat=len(steps)):
                        ok=True; conn=[]
                        for (p,q),ch in zip(steps,choice):
                            if ch==0 and not adj[p][q]: ok=False;break
                            if ch==1: conn.append(r[p][q])
                        if not ok: continue
                        L=k+len(conn)
                        for s in range(10):
                            if hall([x-s for x in conn]): PO[v][u][L][s]=True
    return PO

def ext43_closed(S):
    r=S['r']
    for order in [(0,1,2,3),(0,1,3,2),(0,2,1,3)]:
        rs=[r[order[i]][order[(i+1)%4]] for i in range(4)]
        if hall(rs): return True
    return False
