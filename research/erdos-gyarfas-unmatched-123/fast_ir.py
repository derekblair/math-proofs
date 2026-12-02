from functools import cache
from canonical import unlabelled
from canonical_ir import canonical

def ends(adj, src, steps):
    def go(v,used,k):
        if not k:return 1<<v
        options=adj[v]&~used
        ans=0
        while options:
            bit=options&-options
            options-=bit
            ans |= go(bit.bit_length()-1,used|bit,k-1)
        return ans
    return go(src,1<<src,steps)

def admissible(parent, mask, bad):
    choices=mask
    while choices:
        bit=choices&-choices
        choices-=bit
        if bad[bit.bit_length()-1]&choices:return False
    return True

@cache
def sparse_classes(n):
    if n<=1:return ((0,)*n,)
    seen=set()
    for G in sparse_classes(n-1):
        bad=[ends(G,i,2)|ends(G,i,6) for i in range(n-1)]
        for mask in range(1<<(n-1)):
            if admissible(G,mask,bad):
                nG=tuple(old|(((mask>>i)&1)<<(n-1)) for i,old in enumerate(G))+(mask,)
                seen.add(canonical(nG))
    print("C4,C8-free isomorphism classes",n,len(seen),flush=True)
    return tuple(sorted(seen))

def external_check(maxN):
    # Independently test counted cycle lengths directly against the broad all-graph generator.
    def good(G):
        n=len(G)
        def path(s,v,used,k):
            if not k:return bool(G[v]&(1<<s))
            for w in range(s+1,n):
                if (G[v]>>w&1) and not (used>>w&1) and path(s,w,used|(1<<w),k-1):return True
            return False
        return not any(path(v,v,1<<v,k) for v in range(n) for k in (3,7))
    for n in range(2,maxN+1):
        actual={G for G in unlabelled(n) if good(G)}
        expected=set(sparse_classes(n))
        assert actual==expected,(n,len(actual),len(expected))
