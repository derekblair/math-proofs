from bases import es,tri,sanity,paley,flag,PAL_RED,FLAG_RED
from collections import Counter

def rec_subsets(A):
    n=len(A)
    def rec(S,i):
        yield S
        for v in range(i,n):
            N=A[v]&S
            if any(A[u]&N for u in range(v) if N>>u&1):continue
            yield from rec(S|1<<v,v+1)
    return rec(0,0)

def literal_subsets(A):
    # Unlike rec_subsets, use all supermasks of each graph triangle.
    mask=(1<<len(A))-1
    forbidden=bytearray(mask+1)
    for (u,v),(_,w),_ in tri(A):
        q=(1<<u)|(1<<v)|(1<<w); other=mask^q
        S=other
        while S:
            forbidden[q|S]=1;S=(S-1)&other
        forbidden[q]=1
    return [i for i,x in enumerate(forbidden) if not x]

def imp(E,k):
    R=[1<<i for i in range(2*k)]
    for i,j,c in E:
        R[2*i+c]|=1<<(2*j+1-c)
        R[2*j+c]|=1<<(2*i+1-c)
    for i in range(2*k):
        for j in range(2*k):
            if R[j]>>i&1: R[j]|=R[i]
    return not any((R[2*i]>>(2*i+1))&1 and (R[2*i+1]>>(2*i))&1 for i in range(k))

def satisfies(E,z):
    return all(not (z>>i&1==z>>j&1==c) for i,j,c in E)

def star_data(A,R):
    E=es(A); all_masks=literal_subsets(A)
    assert sorted(rec_subsets(A))==all_masks
    freq=Counter();masks=0
    for S in all_masks:
        V=[i for i in range(len(A)) if S>>i&1]; ix={v:i for i,v in enumerate(V)}
        link=[(ix[i],ix[j],int((i,j) in R)) for i,j in E if i in ix and j in ix]
        k=len(V)
        ok1=imp(link,k)
        ok2=any(satisfies(link,z) for z in range(1<<k))
        assert ok1 and ok2
        freq[k]+=1
        masks+=1
    print(len(A),'single-apex',masks,sorted(freq.items()),flush=True)

if __name__=='__main__':
    for A,R in [(paley(),PAL_RED),(flag(),FLAG_RED)]:
        sanity(A,R);star_data(A,R)
