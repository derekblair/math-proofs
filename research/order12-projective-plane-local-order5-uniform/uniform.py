from common import *
def classes():
    rows=open('appendix.txt').read().splitlines()
    for t in range(0,len(rows),12):
        label=int(rows[t]); M=[]
        for x in rows[t+1:t+12]:
            L=list(map(int,x.split()))
            assert sorted(L)==list(V)
            M.append(tuple(zip(L[::2],L[1::2])))
        assert sorted(e for f in M for e in f)==list(EDGES)
        for F,G in combinations(M,2):
            neigh={v:[]for v in V}
            for x,y in F+G:
                neigh[x].append(y);neigh[y].append(x)
            comps=[];seen=set()
            for v in V:
                if v in seen:continue
                Q=[v];seen.add(v)
                for u in Q:
                    for w in neigh[u]:
                        if w not in seen:Q.append(w);seen.add(w)
                comps.append(len(Q))
            assert comps==([6,6]if label==615 else [12])
        yield label,M

def work(path):
    for name,M in classes():
        D=sorted((len(f),j,f)for j in V for f in [factors(M,j)])[:3]
        A,B,C=[partitions(f,j)for _,j,f in D]
        L=join(path,A,B)
        N=join(path,B,C) if L else []
        for i,j in L: assert compatible(matrix(A[i],B[j]))
        for j,k in N: assert compatible(matrix(B[j],C[k]))
        paths=[(i,j,k)for i,j in L for h,k in N if h==j]
        n=sum(compatible(matrix(A[i],C[k]))for i,_,k in paths)
        print(name,[(j,n)for n,j,_ in D],[len(A),len(B),len(C)],len(L),
              len(N),len(paths),n,flush=True)
        assert n==0
if __name__=='__main__':work(str(Path(sys.argv[1]).resolve()))
