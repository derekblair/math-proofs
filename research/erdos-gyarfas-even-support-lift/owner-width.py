from itertools import combinations
from collections import defaultdict,Counter
import subprocess,sys
p=sys.argv[1] if len(sys.argv)>1 else None
D=open('n11-e16.g6').read().splitlines()
assert len(D)==650 and len(set(D))==650
if p:
    z=subprocess.run([p,'-q','-f','-D4','11','16:16'],capture_output=True,check=True)
    assert sorted(z.stdout.decode().splitlines())==sorted(D)
tot=Counter()
n=11;m=16
for g in D:
    assert ord(g[0])-63==n
    b=''.join(f'{ord(c)-63:06b}' for c in g[1:])
    P=list(combinations(range(n),2))
    E={q for x,q in zip(b,((i,j)for j in range(n)for i in range(j))) if x=='1'}
    assert '1' not in b[n*(n-1)//2:]
    F=sorted(E);assert len(F)==m
    def legal(T):
        A=[set()for _ in range(n)]
        for a,b in T:A[a].add(b);A[b].add(a)
        return len(T)==m and all(len(x)<=4 for x in A) and all(
            len(A[a]&A[b])<=1 for a,b in P)
    assert legal(E)
    ok=[[False]*m for _ in range(m)]
    for i,j in combinations(range(m),2):
        a,b=F[i];c,d=F[j]
        if len({a,b,c,d})!=4:continue
        R=E-{F[i],F[j]}
        def e(x,y):return min(x,y),max(x,y)
        ok[i][j]=ok[j][i]=legal(R|{e(a,c),e(b,d)}) and legal(R|{e(a,d),e(b,c)})
    Gp=[set()for _ in range(n)]
    idx={e:i for i,e in enumerate(F)}
    for x,y in F:Gp[x].add(y);Gp[y].add(x)
    C=set()
    for r in range(n):
        def cycles(u,vertices,edges):
            if len(vertices)==8:
                if r in Gp[u]:C.add(tuple(sorted(edges+[idx[(r,u)]])))
                return
            for v in Gp[u]:
                if v>r and v not in vertices:
                    cycles(v,vertices+[v],edges+[idx[(min(v,u),max(v,u))]])
        cycles(r,[r],[])
    groups=[]
    def partition(i):
        if i==m:
            L=[-1]*m
            for k,Q in enumerate(groups):
                for j in Q:L[j]=k
            if any(len({L[j] for j in c})==8 for c in C):
                # eight distinct owners is already a literal incidence C16
                tot['rainbow C8']+=1
                return
            G=[set()for _ in range(n+len(groups))]
            for j,(a,b) in enumerate(F):
                h=n+L[j];G[h]|={a,b};G[a].add(h);G[b].add(h)
            def has(K):
                for r in range(len(G)):
                    B=defaultdict(list)
                    def walk(v,d,seen):
                        if d==K//2:
                            if any((seen&xs)==((1<<v)|(1<<r)) for xs in B[v]):return True
                            B[v].append(seen)
                            return False
                        return any(z>r and not (seen>>z&1) and walk(z,d+1,seen|1<<z) for z in G[v])
                    if walk(r,0,1<<r):return True
                return False
            for K in (4,8,16):
                if has(K):
                    tot['literal C'+str(K)]+=1;return
            raise AssertionError(('genuine residual',g,L))
        for q in groups:
            if all(ok[i][v] for v in q):
                q.append(i);partition(i+1);q.pop()
        groups.append([i]);partition(i+1);groups.pop()
    partition(0)
print('650 independent complete owner-partition audits:',sorted(tot.items()))
