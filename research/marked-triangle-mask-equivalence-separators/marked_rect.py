from itertools import combinations, product
from random import Random
import fast

def edge(u,v):
    return (u,v) if u<v else (v,u)

SHAPES={}
def gram(C,h):
    assert C and all(len(v)==h for v in C)
    b = len(C)
    SHAPES[(h,b)] = SHAPES.get((h,b),0)+1
    # Reference backend: split into square blocks for verification only.
    # The theorem calls one asymptotically fast rectangular backend.
    B = [[0]*h for _ in range(h)]
    for l in range(0,b,h):
        X=C[l:l+h]
        P=fast.multiply(list(zip(*X)),X)
        for i in range(h):
            for j in range(h):
                B[i][j]+=P[i][j]
    return B

def triangle_dense(A):
    h=len(A)
    P=fast.multiply(A,A)
    num=sum(P[i][j]*A[i][j] for i in range(h) for j in range(h))
    assert num%6==0
    return num//6

def marked_count(n,W,T,D,Q):
    assert D>=1 and Q>=1 and T<=W.keys()
    nd=[0]*n
    for u,v in T: nd[u]+=1; nd[v]+=1
    nbr=[{} for _ in range(n)]
    for (u,v),w in W.items():
        if nd[u] or nd[v]:
            nbr[u][v]=w; nbr[v][u]=w
    H={i for i,d in enumerate(nd) if d>D}
    C={e for e in T if not set(e)<=H}
    result=0
    for e in C:
        a,b=e if e[0] not in H else e[::-1]
        for c,w in nbr[a].items():
            f,g=edge(a,c),edge(b,c)
            if c not in nbr[b] or (f in C and f<e) or (g in C and g<e): continue
            result+=W[e]*w*nbr[b][c]
    idx={u:i for i,u in enumerate(sorted(H))}; h=len(H)
    if not h:return result
    restricted={e:w for e,w in W.items() if set(e)<=H}
    A=[[0]*h for _ in H]
    B=[[0]*h for _ in H]
    for (a,b),w in restricted.items():
        i,j=idx[a],idx[b]
        A[i][j]=A[j][i]=w
        if (a,b) not in T:B[i][j]=B[j][i]=w
    result+=triangle_dense(A)-triangle_dense(B)
    hi=[]
    for c in range(n):
        if c in H:continue
        R=[(v,w) for v,w in nbr[c].items() if v in H and edge(v,c) not in T]
        if len(R)<=Q:
            for (a,u),(b,v) in combinations(R,2):
                e=edge(a,b)
                if e in T:result+=W[e]*u*v
        else:
            x=[0]*h
            for v,w in R:x[idx[v]]=w
            hi.append(x)
    coeff=[(idx[a],idx[b],w) for (a,b),w in restricted.items() if (a,b) in T]
    if hi:
        C0=gram(hi,h)
        result+=sum(C0[i][j]*w for i,j,w in coeff)
    return result

def brute(n,W,T):
    ans=0
    for a,b,c in combinations(range(n),3):
        e=[(a,b),(a,c),(b,c)]
        if all(x in W for x in e) and any(x in T for x in e):
            ans+=W[e[0]]*W[e[1]]*W[e[2]]
    return ans

if __name__=='__main__':
    checks=0
    for word in product(range(3),repeat=6):
        ep=list(combinations(range(4),2))
        W={e:(1,-2,3,-4,5,-6)[i] for i,e in enumerate(ep) if word[i]}
        T={e for i,e in enumerate(ep) if word[i]==2}
        want=brute(4,W,T)
        for D,Q in product(range(1,4),repeat=2):
            assert marked_count(4,W,T,D,Q)==want
            checks+=1
    r=Random(20261130); random_cases=0
    for it in range(250):
        n=r.randrange(1,17)
        W={e:r.randrange(-10,11) for e in combinations(range(n),2) if r.randrange(3)}
        T={e for e in W if r.randrange(3)}
        want=brute(n,W,T)
        for _ in range(10):
            D,Q=r.randrange(1,8),r.randrange(1,8)
            assert marked_count(n,W,T,D,Q)==want
            random_cases+=1
    assert fast.CALLS>0
    print(f'{checks} exhaustive signed-mask threshold checks; {random_cases} randomized signed-mask threshold checks; {fast.CALLS} recursive Strassen calls')

    # Force a truly long middle dimension, plus 1-, 2-, and 3-mark cases.
    n=75
    H=list(range(5))
    T=set(combinations(H,2)) | {(0,n-1)}
    W={e:r.randrange(-10,11) for e in T}
    W.update({(u,v):r.randrange(-10,11) for u in H for v in range(5,n-1)})
    W.update({(1,n-1):3,(2,n-1):2})
    assert marked_count(n,W,T,2,2)==brute(n,W,T)
    assert (5,69) in SHAPES
    print('long-middle exact cross-check: 5 x 69 x 5')
