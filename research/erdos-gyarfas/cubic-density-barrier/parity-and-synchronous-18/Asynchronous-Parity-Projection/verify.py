from itertools import combinations
import argparse,subprocess
p=argparse.ArgumentParser()
p.add_argument('--geng')
args=p.parse_args()
def decode(s,n):
    assert ord(s[0])-63==n
    bits=''.join(f'{ord(c)-63:06b}' for c in s[1:])
    E=[(i,j) for t,(i,j) in zip(bits,((i,j) for j in range(n) for i in range(j))) if t=='1']
    assert len(bits)>=n*(n-1)//2 and '1' not in bits[n*(n-1)//2:]
    return E
def verify(n,m,s):
    E=decode(s,n);assert len(E)==m
    adj=[set() for _ in range(n)]
    for x,y in E:adj[x].add(y);adj[y].add(x)
    assert all(len(A)<=4 for A in adj)
    assert all(len(adj[x]&adj[y])<=1 for x,y in combinations(range(n),2))
    # Construct the literal equality Tanner graph from edge owners and leaves.
    rows=[(x,y) for x,y in E]+[(x,) for x in range(n) for _ in range(4-len(adj[x]))]
    assert all(sum(x in R for R in rows)==4 for x in range(n))
    G=[set() for _ in range(n+len(rows))]
    for i,R in enumerate(rows):
        for x in R:G[x].add(n+i);G[n+i].add(x)
    for L in (4,8):
        for root in range(len(G)):
            def dfs(v,seen,d):
                if d==L-1:return root in G[v]
                return any(u>root and not (seen>>u&1) and dfs(u,seen|1<<u,d+1)
                           for u in G[v])
            assert not dfs(root,1<<root,0)
    assert sum(len(R)%2 for R in rows)==4*n-2*m
lines=open('BOUNDS.log').read().splitlines()
assert len(lines)==17
for index,line in enumerate(lines,1):
    cn,cm,cd,s=line.split()
    n,m,d=map(int,(cn,cm,cd))
    assert n==index and d==4*n-2*m
    verify(n,m,s)
    if args.geng:
        for k in range(m+1,min(2*n,n*(n-1)//2)+1):
            z=subprocess.run([args.geng,'-q','-f','-D4',str(n),str(k)+':'+str(k)],
                             check=True,capture_output=True)
            assert z.stdout==b'',(n,k)
    print(n,m,d,'literal Tanner PASS'+(' + exact maximality' if args.geng else ''))
