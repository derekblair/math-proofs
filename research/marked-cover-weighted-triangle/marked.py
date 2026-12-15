from itertools import combinations, product
from random import Random

def edge(u,v):
    return (u,v) if u<v else (v,u)

def gram(C,h):
    return [[sum(x[i]*x[j] for x in C) for j in range(h)] for i in range(h)]

def triangle_dense(A):
    # Literal arithmetic backend for the dense products in the proof.
    h=len(A)
    P=[[sum(A[i][k]*A[k][j] for k in range(h)) for j in range(h)] for i in range(h)]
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
    for j in range(0,len(hi),h):
        C0=gram(hi[j:j+h],h)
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
    print(f'{checks} exhaustive signed-mask threshold checks; {random_cases} randomized signed-mask threshold checks')
