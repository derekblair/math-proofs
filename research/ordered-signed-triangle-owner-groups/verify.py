from bisect import bisect_left
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def U(a):
    return [[v if j>i else 0 for j,v in enumerate(row)] for i,row in enumerate(a)]

def transpose(a): return list(zip(*a))

def final_matrix(a, E):
    b=[r.copy() for r in a]
    for u,v,d in E: b[u][v]+=d; b[v][u]+=d
    return b

def major(a,E,s):
    assert all(E[i][0]<=E[i+1][0] for i in range(len(E)-1))
    n=len(a); b=final_matrix(a,E)
    A,B=U(a),U(b)
    P,Q,R=matmul(transpose(B),B),matmul(A,A),matmul(A,transpose(A))
    h=[0]*n; snapshots=[]; at=-1; local=0; block=0; rid=None; qs=[]
    for i,(u,v,d) in enumerate(E):
        if u!=at: at=u; h=[0]*n; local=0; block=i; rid=None
        if local and local%s==0:
            rid=len(snapshots); snapshots.append(h.copy()); block=i
        qs.append((rid,block)); h[v]+=d; local+=1
    Z=matmul(snapshots,a)
    return [d*(P[u][v]+Q[u][v]+R[u][v]+(0 if row is None else Z[row][v])
               +sum(d2*a[v2][v] for _,v2,d2 in E[block:i]))
            for i, ((u,v,d),(row,block)) in enumerate(zip(E,qs))]

def lex(a,E):
    assert all(E[i][:2]<=E[i+1][:2] for i in range(len(E)-1))
    A,B=U(a),U(final_matrix(a,E))
    P,Q,R=matmul(transpose(B),B),matmul(B,A),matmul(A,transpose(A))
    return [d*(P[u][v]+Q[u][v]+R[u][v]) for u,v,d in E]

def invert(indices, key):
    if len(indices)<2: return indices,[]
    mid=len(indices)//2
    left,x=invert(indices[:mid],key); right,y=invert(indices[mid:],key)
    pairs=x+y
    i=j=0; seq=[]
    while i<len(left) and j<len(right):
        if key[left[i]]<=key[right[j]]: seq.append(left[i]); i+=1
        else:
            seq.append(right[j]); pairs.extend((t,right[j]) for t in left[i:]); j+=1
    return seq+left[i:]+right[j:],pairs

def arbitrary(a,E,s,fulllex=False):
    n=len(a); o=len(E)
    key=[(u,v) if fulllex else u for u,v,_ in E]
    order=sorted(range(o),key=key.__getitem__)
    simple=(lex(a,[E[i] for i in order]) if fulllex else
            major(a,[E[i] for i in order],s))
    ans=[0]*o
    for i,z in zip(order,simple): ans[i]=z
    lists=[[] for _ in range(n)]; times={}
    for i,(u,v,d) in enumerate(E):
        lists[u].append(i); lists[v].append(i)
        ids,pre=times.setdefault((u,v),([], [a[u][v]]))
        ids.append(i); pre.append(pre[-1]+d)
    seen=set()
    for ids in lists:
        _,pairs=invert(ids,key)
        for j,i in pairs:
            e,f=E[j],E[i]
            assert j<i and key[j]>key[i] and (j,i) not in seen
            seen.add((j,i))
            (x,y)=sorted(set(e[:2])^set(f[:2]))
            k=(x,y) if fulllex else x
            if k<key[j]:
                ticks,pre=times.get((x,y),([], [a[x][y]]))
                w=pre[bisect_left(ticks,i)]
            else:
                assert fulllex and k>key[j]
                w=a[x][y]
            p=e[2]*f[2]*w
            ans[j]-=p; ans[i]+=p
    assert seen=={(j,i) for i in range(o) for j in range(i)
                   if key[j]>key[i] and len(set(E[j][:2])&set(E[i][:2]))==1}
    return ans,len(seen)

def score(a):
    return sum(a[x][y]*a[x][z]*a[y][z] for x,y,z in combinations(range(len(a)),3))

def brute(a,E):
    b=[r.copy() for r in a]; c=score(b); P=[]
    for u,v,d in E:
        b[u][v]+=d; b[v][u]+=d
        z=score(b); P.append(z-c); c=z
    return P

def check(a,E,r):
    b=brute(a,E)
    for l in [False,True]:
        x,I=arbitrary(a,E,r,l)
        assert x==b, (E,l,r,x,b)

def main():
    pairs=[(0,1),(0,2),(1,2)]
    exhaustive=0
    for p in product([-1,0,1],repeat=3):
        a=[[0]*3 for _ in range(3)]
        for (u,v),w in zip(pairs,p): a[u][v]=a[v][u]=w
        for indices in product(range(3),repeat=4):
            for ds in [[1,1,1,1],[1,-1,2,-2]]:
                E=[(*pairs[i],d) for i,d in zip(indices,ds)]
                check(a,E,1+exhaustive%5); exhaustive+=1
    rng=Random(0x9A19D); random_count=300
    for k in range(random_count):
        n=rng.randrange(3,11); a=[[0]*n for _ in range(n)]
        pairs=list(combinations(range(n),2))
        for u,v in pairs: a[u][v]=a[v][u]=F(rng.randrange(-5,6),rng.randrange(1,6))
        E=[(*rng.choice(pairs),F(rng.randrange(-6,7),rng.randrange(1,6)))
           for _ in range(rng.randrange(0,42))]
        check(a,E,1+rng.randrange(8))
    # The third edge had later lex key, and its original former edit
    # must be ignored at the conceptual swap, unlike the star case.
    a=[[0,1,2],[1,0,3],[2,3,0]]
    E=[(1,2,100),(0,2,-5),(0,1,7)]
    check(a,E,1)
    # Two large contiguous reversed components: all cross inversions
    # are disjoint. Each component also has dense/possibly huge mixed support.
    n=22; a=[[int(u!=v) for v in range(n)] for u in range(n)]
    E=[(*p,1) for p in combinations(range(11,22),2)]+[(*p,-1) for p in combinations(range(11),2)]
    ret,I=arbitrary(a,E,4); assert I==0 and ret==brute(a,E)
    # Tripartite square MM -> strictly lex edits.
    X=[[1,2,3],[-2,1,0],[4,1,-3]]
    Y=[[1,0,2],[-1,1,3],[5,2,-4]]
    a=[[0]*9 for _ in range(9)]
    for i,j in product(range(3),repeat=2):
        a[i][3+j]=a[3+j][i]=X[i][j]
        a[3+i][6+j]=a[6+j][3+i]=Y[i][j]
    E=[(i,6+j,1) for i,j in product(range(3),repeat=2)]
    assert lex(a,E)==sum(matmul(X,Y),[])==brute(a,E)
    print(f"PASS {exhaustive} exhaustive signed histories, {random_count} rational histories, ordered MM reduction, and {55**2} disjoint inversions")
if __name__=='__main__': main()
