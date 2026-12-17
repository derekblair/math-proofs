# Round 49: random girth->=6 check of Lemma 49.1 (neighbourhood of a c6=0, e=0 root v; any degrees; the proof uses only girth 6, c6(v)=0, e(v)=0):
#   (i)  N3(u_i) = (N2(v) minus B_i) union {x in N4(v): f_x(i) >= 1}
#   (ii) c6(u_i) = sum_{x in N4(v)} C(f_x(i), 2)       (6-cycles through u_i)
#   (iii) e(u_i) = #{edges xx' inside N4(v): f_x(i) >= 1 and f_x'(i) >= 1}   (lateral edges of N3(u_i))
import sys, itertools
_src=open('../r43/check_r9.py').read(); exec(_src[:_src.index('def check(')])
def c6through(G,u):
    # number of 6-cycles through u: closed walks u-a-b-c-d-e-u simple, /2
    cnt=0
    for a in G[u]:
        for b in G[a]:
            if b==u: continue
            for c in G[b]:
                if c in (u,a): continue
                for d in G[c]:
                    if d in (u,a,b): continue
                    for e in G[d]:
                        if e in (u,a,b,c): continue
                        if u in G[e]: cnt+=1
    return cnt//2
def dist_le(G,a,b,cap):
    d={a:0}; fr=[a]
    for r in range(cap):
        nx=[]
        for x in fr:
            for y in G[x]:
                if y not in d: d[y]=r+1; nx.append(y)
        fr=nx
    return d.get(b)
def randgraph_noC7(n,deg,seed):
    # girth >= 6 and no 7-cycle: add ab only if dist(a,b) = 5 or >= 7 (new cycles have length 6 or >= 8), so e(v) = 0 everywhere
    import random
    R=random.Random(seed); G={i:set() for i in range(n)}; tries=0
    while tries<40*n*deg:
        tries+=1; a,b=R.randrange(n),R.randrange(n)
        if a==b or b in G[a] or len(G[a])>=deg or len(G[b])>=deg: continue
        dd=dist_le(G,a,b,6)
        if dd is None or dd==5: G[a].add(b); G[b].add(a)
    return G
def run(G,name):
    tests=bad=0; roots=0
    for v in G:
        d,L=bfs(G,v)
        if len(L)<5: continue
        N2=set(L[2]); N3=set(L[3]); N4=set(L[4])
        if any(sum(1 for y in G[z] if y in N2)>=2 for z in N3): continue          # c6(v)=0  <=> every N3 vertex has p=1 (girth 6)
        if any(t in N3 for z in N3 for t in G[z]): continue                       # e(v)=0
        ball=set(d)
        roots+=1
        nb=sorted(G[v],key=str)
        for u in nb:
            Bi=set(G[u])-{v}
            def f(x): return sum(1 for z in G[x] if z in N3 for y in G[z] if y in Bi)
            du,_=bfs(G,u)
            N3u=set(w for w in du if du[w]==3)
            pred=(N2-Bi)|set(x for x in N4 if f(x)>=1)
            ok1=N3u==pred
            ok2=c6through(G,u)==sum(f(x)*(f(x)-1)//2 for x in N4)
            eu=sum(1 for a in N3u for b in G[a] if b in N3u)//2
            ok3=eu==sum(1 for x in N4 for y in G[x] if y in N4 and f(x)>=1 and f(y)>=1)//2
            tests+=1; bad+=(not ok1)+(not ok2)+(not ok3)
    print(name,"c6=0,e=0 roots",roots,"neighbour tests",tests,"mismatches",bad,flush=True); return bad
if __name__=="__main__":
    tot=0
    for n,seed in [(4000,5),(12000,6),(20000,7),(30000,8)]: tot+=run(randgraph_noC7(n,6,seed),"rand girth6 noC7 n=%d seed=%d"%(n,seed))
    print("TOTAL bad",tot)
