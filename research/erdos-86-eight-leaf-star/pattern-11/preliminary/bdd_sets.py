"""Reduced ordered Boolean decision diagram for a supplied finite set family."""
from functools import lru_cache

def build(rows,opts):
    N=len(opts); ix={x:i for i,x in enumerate(opts)}
    masks=tuple(sorted({sum(1<<ix[x] for x in S) for S in rows}))
    nodes=[]
    uniq={}
    cache={}
    def rec(i,state):
        if not state:return 0
        if i==N:
            assert state==(0,);return 1
        arg=(i,state)
        if arg in cache:return cache[arg]
        bit=1<<i
        z=tuple(s for s in state if not s&bit)
        o=tuple(s^bit for s in state if s&bit)
        a,b=rec(i+1,z),rec(i+1,o)
        if a==b:ans=a
        else:
            key=(i,a,b)
            if key not in uniq:
                uniq[key]=len(nodes)+2
                nodes.append(key)
            ans=uniq[key]
        cache[arg]=ans
        return ans
    root=rec(0,masks)
    @lru_cache(None)
    def count(k,i):
        if k in (0,1):return k*(1<<(N-i))
        j,a,b=nodes[k-2];assert j>=i
        return (count(a,j+1)+count(b,j+1))<<(j-i)
    def accepts(M):
        q=root
        while q>=2:
            j,a,b=nodes[q-2]
            q=b if M>>j&1 else a
        return q==1
    assert count(root,0)==len(masks) and all(accepts(s) for s in masks)
    return root,nodes
