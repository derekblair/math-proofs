from common import *
def contexts(A,B):
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            if compatible(matrix(x,y)):yield (i,j)
def decode(l):
    xs=tuple(map(int,l.split()))
    assert len(xs)==132
    M=[tuple(zip(xs[i:i+12:2],xs[i+1:i+12:2]))for i in range(0,len(xs),12)]
    assert sorted(e for C in M for e in C)==list(EDGES)
    return M
rows=open(sys.argv[1]).read().splitlines()
assert len(rows)==1086
label=int(sys.argv[2]);M=decode(rows[label])
A,B,C=[partitions(factors(M,i),i)for i in range(3)]
AB=list(contexts(A,B));BC=list(contexts(B,C))
T=[]
for i,j in AB:
 for h,k in BC:
  if h!=j or not compatible(matrix(A[i],C[k])):continue
  T.append((i,j,k))
print(label,len(A),len(B),len(C),len(AB),len(BC),T)
for i,j,k in T:
    v=[A[i],B[j],C[k]]
    for d in range(3,12):
        FD=factors(M,d);D=partitions(FD,d)
        status=[sum(all(compatible(matrix(z,g))for z in v[:k+1]) for g in D) for k in range(3)]
        print(d,len(FD),len(D),status)
        if not status[-1]:break
    else:
        print('UNRESOLVED')
        sys.exit(1)
