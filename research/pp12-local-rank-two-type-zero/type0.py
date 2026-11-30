from catalog import *
S=(1,1,1)
assert all_shapes()[1][0]==S

def emit(path):
    n,A,B=data(S)
    assert (n,len(A),len(B))==(21,399,576)
    with open(path,'w')as f:
        print(n,len(A),len(B),file=f)
        for z,_ in A:print(z,file=f)
        for g in B:print(*g,file=f)

def decoded(path):
    _,T=admissible(S)
    for s in open(path):
        ids=[int(x)for x in s.split()]
        C=tuple(sorted(M for i in ids for M in T[i][1]))
        assert sorted(e for F in C for e in F)==list(E)
        yield C

if __name__=='__main__':
    if sys.argv[1]=='emit':emit(sys.argv[2])
    else:
        for F in decoded(sys.argv[2]):print(0,*(u for M in F for e in M for u in e))
