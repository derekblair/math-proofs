from itertools import combinations
from collections import defaultdict
import subprocess,sys
EXPECT={15:2,16:1,17:5,18:64}
cmd=sys.argv[1] if len(sys.argv)>1 else None
for n,count in EXPECT.items():
    lines=open(f'n{n}.g6').read().splitlines()
    assert len(lines)==count and len(set(lines))==count
    if cmd:
        q=subprocess.run([cmd,'-q','-f','-d4','-D4',str(n)],capture_output=True,check=True)
        assert sorted(q.stdout.decode().splitlines())==sorted(lines)
    switchtests=0
    for s in lines:
        assert ord(s[0])-63==n
        b=''.join(f'{ord(x)-63:06b}' for x in s[1:])
        E={e for k,e in zip(b,((i,j) for j in range(n) for i in range(j))) if k=='1'}
        assert '1' not in b[n*(n-1)//2:]
        def make(F):
            A=[set()for _ in range(n)]
            for i,j in F:A[i].add(j);A[j].add(i)
            return A
        def good(F):
            A=make(F)
            return len(F)==2*n and all(len(r)==4 for r in A) and all(
                len(A[i]&A[j])<=1 for i,j in combinations(range(n),2))
        assert good(E)
        for a,b,c,d in combinations(range(n),4):
            P=[{(a,b),(c,d)},{(a,c),(b,d)},{(a,d),(b,c)}]
            for p in P:
                if p<=E:
                    switchtests+=1
                    assert not all(good((E-p)|q) for q in P)
        A=make(E)
        def dfs(root,path):
            if len(path)==8:return path if root in A[path[-1]] else None
            return next((r for v in sorted(A[path[-1]]) if v>root and v not in path
                         and (r:=dfs(root,path+[v]))),None)
        W=next((s for u in range(n) if (s:=dfs(u,[u]))),None)
        assert W and len(set(W))==8 and all(y in A[x] for x,y in zip(W,W[1:]+W[:1]))
        # Independent adjacency reconstruction in actual incidence subdivision.
        H=[set()for _ in range(3*n)]
        for j,(x,y) in enumerate(sorted(E),n):
            H[x].add(j);H[y].add(j);H[j]|={x,y}
        def has_16():
            for r in range(3*n):
                V=defaultdict(list)
                def walk(v,d,S):
                    if d==8:
                        if any(Q&S==(1<<r|1<<v) for Q in V[v]):return True
                        V[v].append(S)
                        return False
                    return any(z>r and not (S>>z&1) and walk(z,d+1,S|1<<z) for z in H[v])
                if walk(r,0,1<<r):return True
            return False
        assert has_16()
    assert switchtests==count*(n*(2*n-1)-6*n)
    print(n,count,switchtests,'no triple switch; literal projected C8 and subdivision C16 for every graph')
