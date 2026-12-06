"""Typed signed four-relation contraction. All arithmetic is exact."""
from collections import defaultdict,Counter
from itertools import combinations
from math import ceil
PAIRS=list(combinations(range(4),2))
PORTS=[[v for v in range(4) if v!=i] for i in range(4)]

def coordinate(i,j):
    return PORTS[i].index(j)

def group(T,index):
    D=defaultdict(list)
    for row,w in T.items():D[row[index]].append((row,w))
    return D

def projected_pair(R,S,i,j,k,l,D=None):
    P=group(R,coordinate(i,j));Q=group(S,coordinate(j,i))
    out=Counter()
    for x in P.keys()&Q.keys():
        if D is not None and min(len(P[x]),len(Q[x]))>D:continue
        for u,a in P[x]:
            for v,b in Q[x]:
                key=((u[coordinate(i,k)],v[coordinate(j,k)]),
                     (u[coordinate(i,l)],v[coordinate(j,l)]))
                out[key]+=a*b
    return out

def fibers(T,i,k,j,l):
    D=defaultdict(Counter)
    for row,w in T.items():
        D[row[coordinate(i,k)],row[coordinate(i,j)]][row[coordinate(i,l)]]+=w
    return D

def requested(left,right,requests,t,s):
    total=0; EL=set();ER=set();H={}
    for (p,q),a in requests.items():
        if not a or p not in left or q not in right:continue
        L,R=left[p],right[q]
        if min(len(L),len(R))<=t:
            if len(L)>len(R):L,R=R,L
            total+=a*sum(v*R.get(w,0) for w,v in L.items())
        else:
            H[p,q]=a;EL.add(p);ER.add(q)
    A=defaultdict(list);B=defaultdict(list)
    for p in EL:
        for w,z in left[p].items():A[w].append((p,z))
    for q in ER:
        for w,z in right[q].items():B[w].append((q,z))
    heavy=[]
    for w in A.keys()&B.keys():
        if min(len(A[w]),len(B[w]))>s:
            heavy.append(w)
        else:
            for p,a in A[w]:
                for q,b in B[w]:total+=H.get((p,q),0)*a*b
    for (p,q),a in H.items():
        total+=a*sum(left[p].get(w,0)*right[q].get(w,0) for w in heavy)
    return total

def root5_power(m,e):
    # Exact integer ceiling of m^(e/5), for arbitrary big integers.
    p=m**e;L=0;U=max(1,m**e)
    while U-L>1:
        z=(U+L)//2
        if z**5>=p:U=z
        else:L=z
    return U

def count(R,config=None,control=None):
    R=[{r:w for r,w in T.items() if w} for T in R]
    M=max(1,sum(map(len,R)))
    D,t,s=config or tuple(root5_power(M,e) for e in (3,1,4))
    ports={}
    for a,b in PAIRS:
        L=group(R[a],coordinate(a,b));Q=group(R[b],coordinate(b,a))
        ports[a,b]={x:len(L[x])>D and len(Q[x])>D for x in L.keys()&Q.keys()}
    total=0
    # Partition by the full mask on the six port types.
    for mask in range(64):
        st={e:bool(mask>>j&1) for j,e in enumerate(PAIRS)}
        T=[]
        for i,S in enumerate(R):
            T.append({r:w for r,w in S.items() if all(
                ports[(min(i,j),max(i,j))].get(r[coordinate(i,j)])==st[(min(i,j),max(i,j))]
                for j in PORTS[i])})
        if any(not z for z in T):continue
        if mask==63:
            A=projected_pair(T[0],T[1],0,1,2,3)
            B=projected_pair(T[2],T[3],2,3,0,1)
            total+=sum(a*B.get(((x,z),(y,u)),0) for ((x,y),(z,u)),a in A.items())
            if control is not None:control['all-heavy']+=1
        else:
            i,j=next(e for e in PAIRS if not st[e])
            k,l=[x for x in range(4) if x not in (i,j)]
            Q=projected_pair(T[i],T[j],i,j,k,l,D)
            total+=requested(fibers(T[k],k,i,j,l),fibers(T[l],l,i,j,k),Q,t,s)
            if control is not None:control['light']+=1
    return total

def brute(R):
    from itertools import product
    total=0
    for q in product(*(T.items() for T in R)):
        if all(q[i][0][coordinate(i,j)]==q[j][0][coordinate(j,i)] for i,j in PAIRS):
            a=1
            for r,w in q:a*=w
            total+=a
    return total


def dense_pair(R,S,i,j,k,l):
    """Semantic small control for the published all-heavy rectangle wiring."""
    def layout(T,i,j,k,l):
        d=defaultdict(dict)
        for p,w in T.items():
            d[p[coordinate(i,k)],p[coordinate(i,l)]][p[coordinate(i,j)]]=w
        return d
    L,R=layout(R,i,j,k,l),layout(S,j,i,k,l)
    return {((a,c),(b,d)):sum(x*t.get(m,0) for m,x in s.items())
            for (a,b),s in L.items() for (c,d),t in R.items()}


def dense_requested(left,right,Q,t,s,hits):
    """Same selected request/middle partition as the asymptotic algorithm;
    all-heavy exact scalar loop is a semantic stand-in for FMM."""
    total=0;U=set();V=set();R={}
    for (u,v),a in Q.items():
        if not a or u not in left or v not in right:continue
        A,B=left[u],right[v]
        if min(len(A),len(B))<=t:
            if len(A)>len(B):A,B=B,A
            total+=a*sum(w*B.get(z,0) for z,w in A.items())
            hits['small queried fiber']+=1
        else:
            U.add(u);V.add(v);R[u,v]=a
    A=defaultdict(list);B=defaultdict(list)
    for u in U:
        for k,a in left[u].items():A[k].append((u,a))
    for v in V:
        for k,b in right[v].items():B[k].append((v,b))
    Z=set()
    for k in A.keys()&B.keys():
        if min(len(A[k]),len(B[k]))<=s:
            total+=sum(a*b*R.get((u,v),0) for u,a in A[k] for v,b in B[k])
            hits['small middle']+=1
        else:Z.add(k)
    Rxy={(u,v):sum(left[u].get(k,0)*right[v].get(k,0) for k in Z) for u in U for v in V}
    if Z:hits['dense middle']+=1
    return total+sum(a*Rxy[u,v] for (u,v),a in R.items())


def count_algebraic_control(R, config, hits):
    D,t,s=config
    R=[{k:w for k,w in A.items() if w} for A in R]
    fibers_by_port={(i,j):group(R[i],coordinate(i,j)) for i in range(4) for j in PORTS[i]}
    status={}
    for i,j in PAIRS:
        A,B=fibers_by_port[i,j],fibers_by_port[j,i]
        status[i,j]={v:min(len(A[v]),len(B[v]))>D for v in A.keys()&B.keys()}
    total=0
    for mask in range(64):
        H={e:bool((mask>>f)&1) for f,e in enumerate(PAIRS)}
        T=[{p:w for p,w in R[i].items() if all(
            status[min(i,j),max(i,j)].get(p[coordinate(i,j)])==H[min(i,j),max(i,j)]
             for j in PORTS[i])} for i in range(4)]
        if any(not A for A in T):continue
        if mask==63:
            A=dense_pair(T[0],T[1],0,1,2,3)
            B=dense_pair(T[2],T[3],2,3,0,1)
            total+=sum(a*B.get(((x,z),(y,u)),0) for ((x,y),(z,u)),a in A.items())
            hits['dense paired port']+=1
        else:
            i,j=next(e for e in PAIRS if not H[e])
            k,l=[x for x in range(4) if x not in (i,j)]
            Q=projected_pair(T[i],T[j],i,j,k,l,D)
            total+=dense_requested(fibers(T[k],k,i,j,l),fibers(T[l],l,i,j,k),Q,t,s,hits)
    return total
