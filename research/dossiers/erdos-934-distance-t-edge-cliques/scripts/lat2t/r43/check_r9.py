# Round 43: empirical check of the graph inequality behind R9/R10 on real girth->=6 graphs (pure Python).
#   For a root v, branch i (neighbour u_i), with p(y) = #parents of y in N2(v), A(y) = branches of those parents,
#   f_x(i) = #paths v-u_i-z-y-x (x in N4(v)):
#   (R10)  f_x(i) = sum_{y in N(x) cap N3(v)} [i in A(y)]          (identity)
#   (R9)   N_i := sum_{y in N3(v): i in A(y)} (p(y)-1) + sum_{x in N4(v)} (f_x(i)-1)^+  <=  P(u_i) := sum_{w in N3(u_i)} (p_{u_i}(w)-1)
# The roster premise P(u) = cp2(u) + 2cp3(u) <= 2 is NOT tested here (these test graphs are far from extremal).
import random, sys, itertools
def bfs(G,v):
    d={v:0}; fr=[v]; L=[[v]]
    while fr:
        nx=[]
        for a in fr:
            for b in G[a]:
                if b not in d: d[b]=d[a]+1; nx.append(b)
        fr=nx
        if nx: L.append(nx)
    return d,L
def girth_ok_add(G,a,b,g=6):
    # adding ab keeps girth >= g iff dist(a,b) >= g-1
    d={a:0}; fr=[a]
    for r in range(g-2):
        nx=[]
        for x in fr:
            for y in G[x]:
                if y not in d: d[y]=r+1; nx.append(y)
        fr=nx
    return b not in d
def randgraph(n,deg,seed):
    R=random.Random(seed); G={i:set() for i in range(n)}
    tries=0
    while tries<40*n*deg:
        tries+=1; a,b=R.randrange(n),R.randrange(n)
        if a==b or b in G[a] or len(G[a])>=deg or len(G[b])>=deg: continue
        if girth_ok_add(G,a,b): G[a].add(b); G[b].add(a)
    return G
def pg25():
    q=5; pts=[]
    for x in itertools.product(range(q),repeat=3):
        if any(x):
            f=next(c for c in x if c); inv=pow(f,q-2,q); y=tuple(c*inv%q for c in x)
            if y not in pts: pts.append(y)
    G={('p',i):set() for i in range(len(pts))}; G.update({('l',i):set() for i in range(len(pts))})
    for i,a in enumerate(pts):
        for j,b in enumerate(pts):
            if sum(x*y for x,y in zip(a,b))%q==0: G[('p',i)].add(('l',j)); G[('l',j)].add(('p',i))
    return G
def P3(G,u):
    d,L=bfs(G,u)
    if len(L)<4: return 0
    return sum(sum(1 for z in G[w] if d.get(z)==2)-1 for w in L[3])
def check(G,name):
    viol=0; tests=0; tight=0; mx=0; tests12=[0]; viol12=[0]; tests13=[0]; viol13=[0]; mx13=[0]
    for v in G:
        d,L=bfs(G,v)
        if len(L)<4: continue
        nb=sorted(G[v],key=str); br={}
        for i,u in enumerate(nb):
            br[u]=i
        brz={}
        for z in L[2]:
            (u,)=[u for u in G[z] if d.get(u)==1]; brz[z]=br[u]
        A={y:[brz[z] for z in G[y] if d.get(z)==2] for y in L[3]}
        for y in A: assert len(A[y])==len(set(A[y]))
        N4=L[4] if len(L)>4 else []
        for i,u in enumerate(nb):
            fx={}
            for x in N4:
                f=sum(1 for y in G[x] if d.get(y)==3 and i in A[y])
                # direct path count v-u-z-y-x
                fp=sum(1 for z in G[u] if d.get(z)==2 for y in G[z] if d.get(y)==3 and x in G[y])
                assert f==fp, (name,'R10 identity fails')
                fx[x]=f
            Ni=sum(len(A[y])-1 for y in A if i in A[y])+sum(max(0,f-1) for f in fx.values())
            Pu=P3(G,u); tests+=1; mx=max(mx,Ni)
            if Ni>Pu: viol+=1
            if Ni==Pu: tight+=1
        # Lemma 43.3 (R12) at every p>=2 vertex y of v: P(y) >= (p(y)-1) + sum_{x in N(y) cap N4(v)} sum_{t in A(y)} (f_x(t)-1)
        for y in A:
            if len(A[y])<2: continue
            fxt=lambda x,t: sum(1 for yy in G[x] if d.get(yy)==3 and t in A[yy])
            lhs=(len(A[y])-1)+sum(fxt(x,t)-1 for x in G[y] if d.get(x)==4 for t in A[y])
            Py=P3(G,y); tests12[0]+=1
            if lhs>Py: viol12[0]+=1
        # Round 44 R13 (board _39 family) at every x in N4(v):
        #   P(x) >= sum_i (f_x(i)-1)^+ + sum_i (F_i(x)+f_x(i)-5)^+,  F_i(x) = sum_{w in N(x) cap N4(v)} f_w(i)
        fxi={x:[sum(1 for yy in G[x] if d.get(yy)==3 and i in A[yy]) for i in range(len(nb))] for x in N4}
        for x in N4:
            F=[sum(fxi[w][i] for w in G[x] if d.get(w)==4) for i in range(len(nb))]
            lhs=sum(max(0,f-1) for f in fxi[x])+sum(max(0,F[i]+fxi[x][i]-5) for i in range(len(nb)))
            Px=P3(G,x); tests13[0]+=1; mx13[0]=max(mx13[0],lhs)
            if lhs>Px: viol13[0]+=1
    print(name,'n',len(G),'tests',tests,'R9 violations',viol,'tight',tight,'max N_i',mx,'| R12 tests',tests12[0],'violations',viol12[0],'| R13 tests',tests13[0],'violations',viol13[0],'max lhs',mx13[0],flush=True)
    viol+=viol12[0]+viol13[0]
    return viol
bad=check(pg25(),'PG(2,5) incidence')
for s in range(int(sys.argv[1]) if len(sys.argv)>1 else 6):
    n=[120,200,300,433][s%4]; bad+=check(randgraph(n,6,s),'random girth>=6 n=%d seed=%d'%(n,s))
print('TOTAL R9+R12+R13 violations',bad)
