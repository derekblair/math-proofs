# Round 45: independent check of a local45/ext45 solution: build the explicit partial graph (v, u_i, z_ij, all N3 slots,
# the attached x's and free w's with their solved N3 edges), enumerate ALL cycles of length <= 6 by brute force, and report
# girth, per-vertex c6 and, for c6 = 2 vertices, the number of shared edges h. No solver involved.
import sys, itertools, local45 as L
def realize(sol,s=1):
    G={}
    def add(p,q): G.setdefault(p,set()).add(q); G.setdefault(q,set()).add(p)
    for i in range(6):
        add('v',('u',i))
        for j in range(5):
            add(('u',i),('z',i,j))
    y1=('c',0,0,0); y2=('c',0,s,0)
    for i in range(6):
        for j in range(5):
            for k in range(5):
                y=('c',i,j,k)
                if y==('c',1,0,0): y=y1
                if y==('c',2,0,0): y=y2
                add(('z',i,j),y)
    for x,ys in sol.items():
        if x=='cycles': continue
        if x[0]!='w': add(x,x[0])
        for y in ys: add(x,y)
    return G
def cycles(G,maxlen=6):
    out=set(); V=sorted(G,key=str); rank={v:k for k,v in enumerate(V)}
    for s0 in V:
        st=[(s0,[s0])]
        while st:
            v,path=st.pop()
            for w in G[v]:
                if w==s0 and len(path)>=3:
                    c=tuple(path)
                    out.add(frozenset(c) if False else min(c[i:]+c[:i] for i in range(len(c))) if False else tuple(sorted(map(str,c)))+(len(c),))
                elif w not in path and rank[w]>rank[s0] and len(path)<maxlen:
                    st.append((w,path+[w]))
    return out
def report(G):
    # exact cycles with edge sets
    V=sorted(G,key=str); rank={v:k for k,v in enumerate(V)}; cyc={}
    for s0 in V:
        st=[(s0,[s0])]
        while st:
            v,path=st.pop()
            for w in G[v]:
                if w==s0 and len(path)>=3:
                    es=frozenset(frozenset((path[k],path[(k+1)%len(path)])) for k in range(len(path)))
                    cyc[es]=path
                elif w not in path and rank[w]>rank[s0] and len(path)<6:
                    st.append((w,path+[w]))
    lens=sorted(len(p) for p in cyc.values())
    print('cycles of length <= 6:',len(cyc),'lengths',sorted(set(lens)),'(girth >= 6 iff min >= 6)')
    c6={}
    for es,p in cyc.items():
        for v in p: c6.setdefault(v,[]).append(es)
    bad=0
    for v,l in c6.items():
        if len(l)>2: print('  c6>2 at',v,len(l)); bad+=1
        if len(l)==2:
            sh=[e for e in l[0]&l[1] if v in e]
            if len(sh)!=1: print('  h!=1 at',v,len(sh)); bad+=1
    print('vertices on cycles',len(c6),'max c6',max(len(l) for l in c6.values()),'violations',bad)
    return bad,min(lens)
if __name__=="__main__":
    NW=int(sys.argv[1]) if len(sys.argv)>1 else 2
    res,sol,nc=L.solve(1,1,True,NW=NW,needE=True,tl=600)
    print('solve',res)
    G=realize(sol); print('vertices',len(G),'max degree',max(len(G[v]) for v in G))
    report(G)
