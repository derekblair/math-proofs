from functools import lru_cache
from itertools import product

@lru_cache(None)
def rooted(n):
    if n == 1:
        return (0, 1)
    output = []
    for x in range(1, n):
        for a, b in product(rooted(x), rooted(n-x)):
            # The two trees consisting only of one normalized label are single leaves.
            if isinstance(a, int) and a == b:
                continue
            output.append((a,b))
    return output

def literal(t,stem,out):
    if isinstance(t,int):
        yield out + [stem if t==0 else 0]
        return
    for left in (1,2,3):
        if left==stem:
            continue
        for partial in literal(t[0],left,out):
            yield from literal(t[1],stem^left,partial)

def leaf_counts(t):
    if isinstance(t,int):return (int(t==0),int(t==1))
    a,b=map(leaf_counts,t)
    return a[0]+b[0],a[1]+b[1]

def xor(ls):
    w=0
    for z in ls:w^=z
    return w

def cut_literal(t, flags):
    # Outside parent 0, marked maxima endpoints 1 and 2.
    edges=[]
    mid=0
    def branch(t, father):
        nonlocal mid
        if isinstance(t,int):
            edges.append((father,1+t))
            return
        me=mid+3;mid+=1
        edges.append((father,me))
        for child in t:branch(child,me)
    branch(t,0)
    return min(sum(x!=y for u,v in edges
               for x,y in [(S[u],S[v])])
               for inner in product((0,1),repeat=mid) for S in [flags+inner])

def expected(stem,n,m):
    if not n:return {0}
    if not m:return {stem}
    nonstem=set(range(1,4))-{stem}
    return nonstem | ({0} if n>=2 else set()) | ({stem} if m>=2 else set())

def comb(rare,teeth):
    T=rare
    for _ in range(teeth):T=(1-rare,T)
    return T

big=0
for n in range(1,8):
    for tree in rooted(n):
        a,b=leaf_counts(tree)
        for s in (1,2,3):
            assert {xor(A) for A in literal(tree,s,[])} == expected(s,a,b)
        big+=1
print('checked all literal ordered normalized rooted types with 1..7 leaves:',big)
N=0
for rare,teeth,parent,a,b in product(range(2),range(2,12),range(2),range(2),range(2)):
    U=comb(rare,teeth);V=comb(rare,2)
    x,y=(a,b)[rare],(b,a)[rare]
    expected_cut=int(parent!=x) if x==y else 1+int(parent==x)
    assert cut_literal(U,(parent,a,b))==cut_literal(V,(parent,a,b))==expected_cut
    N+=1
print('literal cut equalities, both orientations and all pins:',N)
