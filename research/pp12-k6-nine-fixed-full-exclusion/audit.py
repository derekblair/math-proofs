import collections,sys
def parse(path,order):
    D={}
    for line in open(path):
        row=tuple(map(int,line.split()))
        assert len(row)==15
        i,k,st,*tail=row
        sizes=tail[:4]
        a,b,mask,tests,L,P,T,Q=tail[4:]
        assert 0<=k<234 and 0<=i<17426 and st in (0,1,2)
        assert i not in D and 0<=mask<16 and a in (4,6,8,10)
        assert min(tests,L,P,T,Q)>=0
        assert len(sizes)==4 and all(x>=-1 for x in sizes)
        n=(a-4)//2
        visited={j for j in range(4)if sizes[j]>=0}
        assert bool(visited) and set(order[:len(visited)])==visited
        assert all(j in visited and 0<sizes[j]<=500 for j in range(4)if mask>>j&1)
        assert tests<=sum(sizes[j]**2 for j in range(4)if mask>>j&1)
        if st==0:
            assert a==4+2*order[len(visited)-1] and sizes[n]==0 and b==-1
            assert (L,P,T,Q)==(0,0,0,0)
        elif st==1:
            assert a==4+2*order[len(visited)-1] and (mask>>n)&1 and b==-1
            assert tests>=sizes[n]**2 and (L,P,T,Q)==(0,0,0,0)
        else:
            rank=sorted((x,4+2*j)for j,x in enumerate(sizes))
            assert rank[0][0]>0 and (a,b)==(rank[0][1],rank[1][1])
            assert L<=sizes[n]**2 and T<=P and (T>0 or Q==0)
        D[i]=(row,sizes,st,Q)
    return D
def audit(paths,idxs):
    A=parse(paths[0],list(range(4)));B=parse(paths[1],list(reversed(range(4))))
    assert list(A)==list(B)==idxs
    for i in idxs:
        t,p,f,q=A[i];u,e,g,r=B[i]
        assert t[1]==u[1]
        assert all(a==b for a,b in zip(p,e)if min(a,b)>=0)
        if f==g==2:assert t[7:9]==u[7:9] and t[11:]==u[11:]
        if q or r:print('residual',i,t,u)
    for name,D in zip(('primary','alternate'),(A,B)):
        a=collections.Counter(t[2]for t in D.values())
        by_pack=collections.defaultdict(lambda:[0,0])
        for row,p,s,q in D.values():
            by_pack[row[1]][0]+=1
            by_pack[row[1]][1]+=sum(x>=0 for x in p)
        print(name,'cases',len(D),'certificate types',sorted(a.items()),
              'domains per pack',sorted(by_pack.items()),
              'probe checks',sum(row[10]for row,*_ in D.values()),
              'fallback links, paths, triangles, quartets',[sum(row[j]for row,*_ in D.values())for j in range(11,15)])
    return all(v[3]==0 for D in (A,B)for v in D.values())
if __name__=='__main__':
    ii=[int(l.split()[0])for l in open(sys.argv[3])]
    if not audit(sys.argv[1:3],ii):sys.exit(2)
