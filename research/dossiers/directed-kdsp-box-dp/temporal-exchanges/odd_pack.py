from itertools import product,combinations
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction

def structure(m):
    k=3*m+1
    def edge(i,j):return tuple(sorted((i,j)))
    G=[[] for _ in range(m)]
    for h in range(m):
        for z in (0,1):
            u=m+1+2*h+z
            G[h].append([edge(h,u),edge(u,h+1)])
    color=[]
    for h in range(m):
        adj=[[] for _ in range(k)]
        for i,j in [(0,m)]+[e for j in range(m) if j!=h for branch in G[j] for e in branch]:
            adj[i].append(j);adj[j].append(i)
        cc={}
        for i in range(k):
            if i in cc:continue
            cc[i]=0; todo=[i]
            for u in todo:
                for v in adj[u]:
                    if v in cc:assert cc[v]!=cc[u]
                    else:cc[v]=1-cc[u];todo.append(v)
        color.append(cc)
    words=list(product(range(2),repeat=m))
    edges=[set([(0,m)]+[e for s in range(m) for e in G[s][w[s]]]) for w in words]
    assert all(len(g)==2*m+1 for g in edges)
    ranks=[{t:p for p,t in enumerate(sorted(range(len(words)),key=lambda t:tuple((words[t][h]^color[h][i]) for h in range(m))))} for i in range(k)]
    return k,words,edges,ranks,color

def audit(m):
    k,w,edges,ranks,_=structure(m)
    for u,v in combinations(range(len(w)),2):
        for i,j in edges[u]&edges[v]:
            assert (ranks[i][u]<ranks[i][v]) != (ranks[j][u]<ranks[j][v])
    return len(w),k

def geometry(m, certify=False, replay=None):
    k,w,Es,ranks,_=structure(m)
    n=len(w);cnt=2*n*k*k
    ix=lambda t,end,i,j: ((2*t+end)*k+i)*k+j
    I=[];J=[];V=[];B=[]
    def add(terms,r=0):
        u=len(B);B.append(r)
        for j,v in terms:I.append(u);J.append(j);V.append(v)
    for i in range(k):
        order=sorted(range(n),key=ranks[i].__getitem__)
        ends=[(t,p) for t in order for p in (0,1)]
        for (t,a),(u,b) in zip(ends,ends[1:]):
            for h in range(k):
                if i!=h:add([(ix(u,b,i,h),1),(ix(t,a,i,h),-1)])
    for t,E in enumerate(Es):
        for i,j in sorted(E):
            for a,b in [(i,j),(j,i)]:
                for h in range(k):add([(ix(t,1,b,h),1),(ix(t,0,a,h),-1),(cnt,-1)])
                cnt+=1
            add([(cnt-2,1),(cnt-1,1)],-1)
    A=coo_matrix((V,(I,J)),shape=(len(B),cnt)).tocsr()
    bounds=[(0,0) if i==h else (None,None) for t in range(n) for end in range(2) for i in range(k) for h in range(k)]+[(None,None)]*(cnt-2*n*k*k)
    free=[j for j,b in enumerate(bounds) if b==(None,None)]
    def verify_dual(coeffs):
        y=[Fraction() for _ in B]
        for i,x in coeffs:
            assert y[i]==0 and Fraction(x)>0
            y[i]=Fraction(x)
        z=[Fraction() for _ in bounds]
        for i,j,w in zip(I,J,V):z[j]+=w*y[i]
        assert all(z[j]==0 for j in free) and sum(a*b for a,b in zip(y,B))==-1
    if replay is not None:
        verify_dual(replay)
        return 2
    r=linprog([0]*cnt,A_ub=A,b_ub=B,bounds=bounds,method="highs")
    if r.status==2 and certify:
        from scipy.sparse import vstack
        D=vstack((A[:,free].T,coo_matrix([B]))).tocsr()
        q=linprog([1]*len(B),A_eq=D,b_eq=[0]*len(free)+[-1],bounds=(0,None),method='highs')
        assert q.success
        y=[Fraction(float(t)).limit_denominator(100000) for t in q.x]
        support=[(i,str(x)) for i,x in enumerate(y) if x]
        verify_dual(support)
        print('exact dual support',len(support),'rows',len(B),flush=True)
        return support
    if r.status!=0:return r.status
    x=list(map(lambda t: Fraction(float(t)).limit_denominator(100000),r.x))
    v=[Fraction() for _ in B]
    for i,j,w in zip(I,J,V):v[i]+=w*x[j]
    assert all(p<=q for p,q in zip(v,B))
    return 0

if __name__=='__main__':
    import json
    from pathlib import Path
    from sys import argv
    p=Path(__file__).with_name("odd-pack-m3-farkas.json")
    if '--regenerate' in argv:
        p.write_text(json.dumps(geometry(3,certify=True),indent=2)+'\n')
    for m in (1,2):
        a,b=audit(m)
        assert geometry(m)==0
        print(f'geometric primal checked: {a} blocks on {b} labels')
    for m in (3,4,5,6,7,8,9):
        a,b=audit(m)
        if m==3:
            assert geometry(m,replay=json.loads(p.read_text()))==2
            print("52-row Farkas separation checked at m=3 without optimizing")
        print(f'abstract nonrepeat checked: {a} blocks on {b} labels')
