from itertools import product

def get(dim,T,a,b):
    add=lambda x,y:tuple((p+q)%3 for p,q in zip(x,y))
    X=list(product(range(3),repeat=dim))
    V=list(product(range(2),range(2),X))
    A={v:set() for v in V}
    def edge(x,y):
        A[x].add(y)
        A[y].add(x)
    for x in X:
        for r,t in enumerate((a,b)):
            edge((0,r,x),(1,r,x))
            edge((0,r,x),(1,r,add(T(x),t)))
        edge((0,0,x),(1,1,x))
    for length in (4,8,16,32):
        def find(path,used):
            v=path[-1]
            if len(path)==length:
                return path if path[0] in A[v] else None
            for w in sorted(A[v]-used):
                out=find(path+[w],used|{w})
                if out is not None:return out
        for v in V:
            R=find([v],{v})
            if R is not None:
                assert len(R)==len(set(R))==length
                assert all(R[(j+1)%length] in A[u] for j,u in enumerate(R))
                return R
    raise AssertionError((dim,a,b))

for delta in range(3):
    P=get(2,lambda x:(x[0],(x[1]+x[0])%3),(1,0),(2,delta))
    print('line',delta,len(P),P)
for s in range(3):
    P=get(3,lambda x:(x[0],x[1],(x[2]+s*x[0]+(s+1)*x[1])%3),(1,0,0),(0,1,0))
    print('plane',s,len(P),P)
