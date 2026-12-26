"""Private exact cost prototype for ATSP with a supplied majority block-additive core.

Pure Python; no dependencies. Run with --self-test for literal-tour comparisons.
Independent from baseline apart from the shortest-augmenting-path Hungarian routine.
"""
from itertools import combinations, permutations, product
from random import Random
import argparse

def assignment(w):
    # Shortest-augmenting-path Hungarian algorithm for a rectangular matrix.
    if not w:return 0
    r,c=len(w),len(w[0])
    assert 0<r<=c and all(len(row)==c for row in w)
    u=[0]*(r+1);v=[0]*(c+1)
    p=[0]*(c+1);way=[0]*(c+1)
    for i in range(1,r+1):
        p[0]=i
        j0=0
        minv=[None]*(c+1)
        used=[False]*(c+1)
        while True:
            used[j0]=True
            delta=None;j1=0
            i0=p[j0]
            for j in range(1,c+1):
                if used[j]:continue
                cur=w[i0-1][j-1]-u[i0]-v[j]
                if minv[j] is None or cur<minv[j]:
                    minv[j]=cur;way[j]=j0
                if delta is None or minv[j]<delta:delta=minv[j];j1=j
            assert delta is not None
            for j in range(c+1):
                if used[j]:u[p[j]]+=delta;v[j]-=delta
                elif minv[j] is not None:minv[j]-=delta
            j0=j1
            if p[j0]==0:break
        while j0:
            j1=way[j0];p[j0]=p[j1];j0=j1
    return sum(w[i-1][j-1] for j,i in enumerate(p) if j>0 and i>0)

def improve(D, k, val):
    old = D.get(k)
    if old is None or val < old:
        D[k] = val


def cover_profiles(w, X, src, sink, colsrc, rowsink, a, b, ends=None):
    """Each map key is a flattened col(exit)×row(entrance) bridge count matrix."""
    zero = (0,)*(a*b)
    ends = {} if ends is None else ends
    src, sink = set(src), set(sink)
    if not set(ends)<=src or not set(ends.values())<=sink:return {}
    both = src & sink
    fixed = list(zero)
    for x in both:
        if ends.get(x,x)!=x:return {}
        fixed[colsrc[x]*a + rowsink[x]] += 1
    src = tuple(sorted(src-both))
    sink -= both
    Q = tuple(sorted(set(X)-both-set(src)))
    if not Q:
        return {tuple(fixed):0} if not src else {}
    if not src:
        return {}

    def step(x, y, qseen):
        if x not in sink:
            return w[x][y]
        return w[src[qseen]][y] if qseen < len(src) else None

    def go(V, qseen, first, last):
        if len(V) == 1:
            if first != last or first != V[0]:
                return {}
            if first not in sink:
                return {zero:0}
            if qseen >= len(src) or ends.get(src[qseen],first)!=first:
                return {}
            M = list(zero)
            M[colsrc[src[qseen]]*a + rowsink[first]] = 1
            return {tuple(M):0}
        if first == last:
            return {}
        h = len(V)//2
        out = {}
        middle = tuple(x for x in V if x not in (first,last))
        for A in combinations(middle,h-1):
            L = (first,*A)
            R = tuple(x for x in V if x not in L)
            after = qseen + sum(x in sink for x in L)
            left, right = {}, {}
            for x in L:
                if len(L)>1 and x==first:
                    continue
                for y in R:
                    if len(R)>1 and y==last:
                        continue
                    c = step(x,y,after)
                    if c is None:
                        continue
                    if x not in left:
                        left[x] = go(L,qseen,first,x)
                    if not left[x]:
                        continue
                    if y not in right:
                        right[y] = go(R,after,y,last)
                    for U,u in left[x].items():
                        for W,v in right[y].items():
                            M = tuple(i+j for i,j in zip(U,W))
                            improve(out,M,u+v+c)
        return out

    out = {}
    for first in Q:
        start = w[src[0]][first]
        if start is None:
            continue
        for last in sink:
            for M,c in go(Q,0,first,last).items():
                improve(out,tuple(i+j for i,j in zip(M,fixed)),start+c)
    return out


def histograms(cap, demand):
    """All exact nonnegative count vectors bounded by cap."""
    H = [0]*len(cap)
    suf = [0]*(len(cap)+1)
    for i in range(len(cap)-1,-1,-1):
        suf[i] = suf[i+1]+cap[i]
    def go(i,n):
        if i==len(cap):
            if n==0: yield tuple(H)
            return
        for x in range(max(0,n-suf[i+1]),min(cap[i],n)+1):
            H[i]=x
            yield from go(i+1,n-x)
    yield from go(0,demand)


def endpoint_assignment(c, rem, src, sink, marksrc, marksink, rowtype, coltype, a, b, middle):
    """Assignment with a role for every real endpoint and every unused label."""
    N = len(rem)
    rows = []
    for x,t in zip(src,marksrc):
        rows.append([c[u][x] if coltype[u]==t else None for u in rem])
    for x,t in zip(sink,marksink):
        rows.append([c[x][u] if rowtype[u]==t else None for u in rem])
    for k,n in enumerate(middle):
        for _ in range(n):
            rows.append([0 if coltype[u]*a + rowtype[u]==k else None for u in rem])
    assert len(rows)==N and all(len(L)==N for L in rows)
    W = max((abs(x) for L in rows for x in L if x is not None),default=0)
    pen = 2*N*W+1
    v = assignment([[pen if x is None else x for x in L] for L in rows])
    return v if v <= N*W else None


def stitch(Q, bridges, a, b):
    """Min-cost Eulerian type multigraph completion by transportation enumeration."""
    X = [sum(bridges[j*a+i] for j in range(b)) for i in range(a)]
    C = [sum(bridges[j*a+i] for i in range(a)) for j in range(b)]
    support = {i for i in range(a) if X[i]} | {a+j for j in range(b) if C[j]}
    if not support:
        return None
    N = a+b
    base = [0]*N
    for j in range(b):
        for i in range(a):
            if bridges[j*a+i]:
                base[i] |= 1<<(a+j)
                base[a+j] |= 1<<i
    def connected(adj):
        seed = min(support)
        seen, queue = {seed}, [seed]
        for x in queue:
            mask = adj[x]
            while mask:
                bit = mask & -mask
                mask ^= bit
                y = bit.bit_length()-1
                if y not in seen:
                    seen.add(y); queue.append(y)
        return seen==support

    def go(i,cap,adj,cost):
        if i==a:
            return cost if connected(adj) else None
        out = None
        for h in histograms(cap,X[i]):
            e = adj.copy()
            for j,v in enumerate(h):
                if v:
                    e[i] |= 1<<(a+j)
                    e[a+j] |= 1<<i
            val = go(i+1,tuple(n-v for n,v in zip(cap,h)),e,
                     cost+sum(Q[i][j]*v for j,v in enumerate(h)))
            if val is not None and (out is None or val<out):
                out=val
        return out

    return go(0,tuple(C),base,0)


def solve(w, core, rowtype, coltype, Q, row=None, col=None):
    n=len(w)
    if n<=1:
        return 0
    U=tuple(sorted(set(core)))
    V=tuple(x for x in range(n) if x not in U)
    if len(U)<=len(V):
        raise ValueError("strict majority core required")
    a=len(Q); b=len(Q[0])
    assert a and b and all(len(L)==b for L in Q)
    assert all(0<=rowtype[u]<a and 0<=coltype[u]<b for u in U)
    row=[0]*n if row is None else row
    col=[0]*n if col is None else col
    c=[[None if x==y else w[x][y]-row[x]-col[y] for y in range(n)] for x in range(n)]
    if any(c[x][y]!=Q[rowtype[x]][coltype[y]] for x in U for y in U if x!=y):
        raise ValueError("incorrect core decomposition")
    shift=sum(row)+sum(col)
    if not V:
        H=[0]*(a*b)
        for u in U:
            H[coltype[u]*a + rowtype[u]]+=1
        val=stitch(Q,tuple(H),a,b)
        assert val is not None
        return val+shift

    p,m=len(U),len(V)
    answer=None
    for d in range(1,m+1):
        for s in range(min(m-d,p-2*d)+1):
            for single in combinations(U,s):
                rem=tuple(x for x in U if x not in single)
                if len(rem)<2*d: continue
                X=(*V,*single)
                cw=[L.copy() for L in c]
                for u in single:
                    for v in single:
                        cw[u][v]=None
                cap=[0]*(a*b)
                for u in rem:
                    cap[coltype[u]*a+rowtype[u]]+=1
                acol=tuple(j for j in range(b) if any(cap[j*a+i] for i in range(a)))
                arow=tuple(i for i in range(a) if any(cap[j*a+i] for j in range(b)))
                for src in combinations(V,d):
                    for sink in combinations(V,d):
                        for marksrc in product(acol,repeat=d):
                            for marksink in product(arow,repeat=d):
                                D=cover_profiles(cw,X,src,sink,dict(zip(src,marksrc)),
                                                 dict(zip(sink,marksink)),a,b)
                                if not D: continue
                                for H in histograms(cap,len(rem)-2*d):
                                    ep=endpoint_assignment(c,rem,src,sink,marksrc,marksink,
                                                           rowtype,coltype,a,b,H)
                                    if ep is None: continue
                                    for M,v in D.items():
                                        st=stitch(Q,tuple(x+y for x,y in zip(M,H)),a,b)
                                        if st is not None and (answer is None or ep+v+st<answer):
                                            answer=ep+v+st
    assert answer is not None
    return answer+shift


def direct(w):
    n=len(w)
    return min(sum(w[x][y] for x,y in zip((0,*p),(*p,0)))
               for p in permutations(range(1,n))) if n>1 else 0


def direct_cover(w,X,src,sink,cs,ss,a,b):
    """Independent definitions: choose bijection sources→sinks and permute interior labels."""
    out={}
    src=tuple(src)
    both=set(src)&set(sink)
    foot=tuple(x for x in sink if x not in both)
    head=tuple(x for x in src if x not in both)
    R=tuple(x for x in X if x not in src and x not in sink)
    if not head and R: return {}
    for order in permutations(foot):
        M=[0]*(a*b)
        for u,v in [*zip(head,order),*((v,v) for v in both)]:
            M[cs[u]*a+ss[v]]+=1
        for perm in permutations(R):
            for cuts in combinations(range(len(R)+len(head)-1),len(head)-1) if head else [()]:
                Bs=[]
                if head:
                    delim=(-1,*cuts,len(R)+len(head)-1)
                    for j,(u,v) in enumerate(zip(head,order)):
                        seg=perm[delim[j]+1-j:delim[j+1]-j]
                        Bs.extend(zip((u,*seg),(*seg,v)))
                arcs=[w[u][v] for u,v in Bs]
                if all(v is not None for v in arcs):
                    improve(out,tuple(M),sum(arcs))
    return out


def self_test():
    rng=Random(0xe4317)
    cover_tests=tour_tests=quota_tests=stitch_tests=0
    for n in range(2,8):
        for _ in range(18):
            U=tuple(range(n));d=rng.randrange(1,min(3,n)+1)
            A=tuple(sorted(rng.sample(U,d)));B=tuple(sorted(rng.sample(U,d)))
            a,b=rng.choice(((1,2),(2,1),(2,2),(2,3),(3,2)))
            t={v:rng.randrange(b) for v in A};s={v:rng.randrange(a) for v in B}
            w=[[None if x==y or rng.randrange(6)==0 else rng.randrange(-10,11) for y in U] for x in U]
            x=cover_profiles(w,U,A,B,t,s,a,b)
            y=direct_cover(w,U,A,B,t,s,a,b)
            assert x==y,(n,A,B,t,s,x,y)
            cover_tests+=1
    for n in range(2,8):
        for _ in range(32):
            U=tuple(range(n));d=rng.randrange(1,n//2+1)
            a,b=rng.choice(((1,2),(2,1),(2,2),(2,3),(3,2)))
            A=rng.choices(range(a),k=n);B=rng.choices(range(b),k=n)
            S=tuple(range(n,n+d));T=tuple(range(n+d,n+2*d))
            w=[[rng.randrange(-2**70,2**70) for _ in range(n+2*d)] for _ in range(n+2*d)]
            rs=rng.choices(range(b),k=d);rt=rng.choices(range(a),k=d)
            h=[0]*(a*b)
            for x in rng.sample(U,n-2*d): h[B[x]*a+A[x]]+=1
            v=endpoint_assignment(w,U,S,T,rs,rt,A,B,a,b,h)
            z=None
            for p in permutations(U,2*d):
                if any(B[x]!=j for x,j in zip(p[:d],rs)) or any(A[x]!=j for x,j in zip(p[d:],rt)):continue
                hh=[0]*(a*b)
                for x in U:
                    if x not in p:hh[B[x]*a+A[x]]+=1
                if hh!=h:continue
                vv=sum(w[x][y] for x,y in zip(p[:d],S))+sum(w[y][x] for x,y in zip(p[d:],T))
                if z is None or vv<z:z=vv
            assert v==z,(n,a,b,h,v,z)
            quota_tests+=1
    assert stitch([[0,3],[7,0]],(1,0,0,1),2,2)==10
    for n in range(1,9):
        for _ in range(14):
            a,b=rng.choice(((1,2),(2,1),(2,2),(2,3),(3,2)))
            Q=[[rng.randrange(-2**90,2**90) for _ in range(b)] for _ in range(a)]
            pairs=[(rng.randrange(b),rng.randrange(a)) for _ in range(n)]
            H=[0]*(a*b)
            for j,i in pairs:H[j*a+i]+=1
            A=[[Q[pairs[x][1]][pairs[y][0]] for y in range(n)] for x in range(n)]
            actual=Q[pairs[0][1]][pairs[0][0]] if n==1 else direct(A)
            assert stitch(Q,tuple(H),a,b)==actual
            stitch_tests+=1
    for n in range(2,9):
        for m in range((n-1)//2+1):
            for trial in range(8 if n<8 else 4):
                core=set(rng.sample(range(n),n-m))
                a,b=rng.choice(((1,1),(1,2),(2,1),(2,2),(2,3),(3,2)))
                A=rng.choices(range(a),k=n);B=rng.choices(range(b),k=n)
                scale=1<<rng.randrange(2,150)
                r=[rng.randrange(-scale,scale) for _ in range(n)]
                s=[rng.randrange(-scale,scale) for _ in range(n)]
                Q=[[rng.randrange(-scale,scale) for _ in range(b)] for _ in range(a)]
                w=[[r[x]+s[y]+Q[A[x]][B[y]] if x in core and y in core else rng.randrange(-scale,scale)
                    for y in range(n)] for x in range(n)]
                got,want=solve(w,core,A,B,Q,r,s),direct(w)
                assert got==want,(n,m,core,a,b,A,B,got,want)
                tour_tests+=1
    print(f'{tour_tests} literal tours; {cover_tests} profiled covers; {quota_tests} exact joint-usage assignments; {stitch_tests} literal bridge-cycle stitches')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--self-test',action='store_true')
    args=p.parse_args()
    if args.self_test:self_test()
    else:p.print_help()
