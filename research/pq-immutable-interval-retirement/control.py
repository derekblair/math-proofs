from collections import deque
def build(g):
    labels=[]
    out=[]
    atomic={}
    pair={}
    def label(a,b):
        identifier=len(labels)
        labels.append((a,b))
        out.append(set())
        return identifier
    def block(a,b):
        n=b-a+1
        if n==1:
            atomic[a]=label(a,b)
            pair[a,b]=([atomic[a]],[atomic[a]])
            return pair[a,b]
        m=(a+b)//2
        PL,SL=block(a,m)
        PR,SR=block(m+1,b)
        P=[label(a,a+i) for i in range(n)]
        S=[label(b-i,b) for i in range(n-1)]+[P[-1]]
        pair[a,b]=(P,S)
        for path in (P,S):
            for j in range(1,n):
                out[path[j]].add(path[j-1])
            step=4
            while step<=n:
                for j in range(0,n,step):
                    out[path[j+step-1]].add(path[j])
                step*=2
        h=n//2
        for size in range(1,n+1):
            if size<=h:
                out[P[size-1]].add(PL[size-1])
                out[S[size-1]].add(SR[size-1])
            else:
                out[P[size-1]].update((PL[-1],PR[size-h-1]))
                out[S[size-1]].update((SR[-1],SL[size-h-1]))
        return P,S
    block(0,g-1)
    def canonical(l,r,a=0,b=g-1):
        if l>r:return ()
        P,S=pair[a,b]
        if l==a:return (P[r-a],)
        if r==b:return (S[b-l],)
        m=(a+b)//2
        if r<=m:return canonical(l,r,a,m)
        if l>m:return canonical(l,r,m+1,b)
        return (pair[a,m][1][m-l],pair[m+1,b][0][r-m-1])
    return labels,out,atomic,canonical
def check(g):
    labels,out,atomic,C=build(g)
    h=g.bit_length()-1
    assert len(labels)==2*g*h+1
    assert sum(map(len,out))==6*g*h-6*(g-1)
    ds=[]
    atoms=set(atomic.values())
    for i,(l,r) in enumerate(labels):
        s={i:0}
        todo=deque(s)
        for j in out[i]:
            assert l<=labels[j][0]<=labels[j][1]<=r
            assert labels[j]!=(l,r) or j<i
        while todo:
            j=todo.popleft()
            for w in out[j]:
                if w not in s:
                    s[w]=s[j]+1
                    todo.append(w)
        assert s.keys()&atoms=={atomic[z] for z in range(l,r+1)}
        ds.append(s)
    md=cnt=split=0
    local={(a,b):C(a,b) for a in range(g) for b in range(a,g)}
    def charge(U,V):
        nonlocal md
        for v in V:
            costs=[ds[u][v] for u in U if v in ds[u]]
            assert costs
            md=max(md,min(costs))
    for (a,b),U in local.items():
        for l in range(a,b+1):
            for r in range(l,b+1):
                charge(U,local[l,r])
                cnt+=int((a,b)!=(l,r))
        for t in range(a,b+1):
            if a<t:
                charge(U,local[a,t-1])
                split+=1
            if t<b:
                charge(U,local[t+1,b])
                split+=1
    print(g,len(labels),sum(map(len,out)),cnt,split,md)
if __name__=='__main__':
    for j in range(1,7):
        g=1<<j
        check(g)
    g,d=512,8
    _,_,_,C=build(g)
    runs=[(t+1,t+g//d-1) for t in range(0,g,g//d)]
    assert sum(len(C(a,b)) for a,b in runs)==d
    assert d*((g//d).bit_length()-1)==48
    print('512 slots; 8 separated retirements; 8 vs 48 protected seeds')
