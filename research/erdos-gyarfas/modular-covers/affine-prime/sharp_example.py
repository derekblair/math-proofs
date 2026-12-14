"""Directly check explicit lifts with no length 4,8,16 cycle."""
from pathlib import Path
from math import isqrt

def witness_from_certificate(n,q):
    nodes={}; root=None
    for line in Path(f'cover{n}.txt').read_text().splitlines():
        tag,*s=line.split(); a=list(map(int,s))
        if tag=='root' and a[1]==q: root=a[2]
        elif tag=='node': nodes[a[0]]=a[2:2+a[1]]
    assert root is not None
    return nodes[root]

def graph(n,p,q,A):
    z=next(w for w in range(2,p) if not (w*w+w+1)%p)
    power=(1,z,z*z%p)
    adj=[{} for _ in range(n)]
    cls=list(range(n)); k=0
    for u in range(n):
        for v in range(u+1,n):
            if not (u//3!=v//3 if n==6 else (u^v).bit_count()==1):continue
            a,b=0,0
            if cls[u]!=cls[v]:
                f,g=cls[u],cls[v]
                cls=[f if x==g else x for x in cls]
            else:
                a,b=A[k],q//3**k%3;k+=1
            adj[u][v]=(a,b)
            adj[v][u]=(-power[(-b)%3]*a%p,-b%3)
    return adj,power

def check(n,p,q,A):
    adj,power=graph(n,p,q,A)
    def has_cycle(L):
        for i in range(n):
            S={(i,0,0)}
            def dfs(u,h,e,left):
                if left==1:
                    if i not in adj[u]:return False
                    a,b=adj[u][i]
                    return (h+power[e]*a)%p==0 and (e+b)%3==0
                for v,(a,b) in adj[u].items():
                    if v<i:continue
                    s=(v,(h+power[e]*a)%p,(e+b)%3)
                    if s in S:continue
                    S.add(s)
                    if dfs(*s,left-1):return True
                    S.remove(s)
                return False
            if dfs(i,0,0,L):return True
        return False
    if any(has_cycle(l) for l in (4,8,16)):return False
    walk=witness_from_certificate(n,q)
    assert len(walk)==33
    h=e=0;S={(walk[0],0,0)}
    for i,(u,v) in enumerate(zip(walk,walk[1:])):
        a,b=adj[u][v]
        h,e=(h+power[e]*a)%p,(e+b)%3
        s=(v,h,e)
        if i==31: assert s==(walk[0],0,0)
        else:
            assert s not in S
            S.add(s)
    assert len(S)==32
    return True

if __name__=='__main__':
    examples=((6,139,1,[0,64,104,73]),(8,103,36,[15,75,0,98,41]),
              (6,1000003,1,[0,11,121,1331]),(8,1000003,36,[1,11,0,1331,14641]))
    for n,p,q,A in examples:
        assert p%3==1 and all(p%d for d in range(2,isqrt(p)+1))
        assert any(x and not (q//3**i%3) for i,x in enumerate(A)) and q
        assert check(n,p,q,A)
        print('sharp',n,p,q,A)
