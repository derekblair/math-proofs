from model import *
def emit():
    A,S,P,R=classify()
    free_indices=tuple(i for i in range(66)if J[i]>i)
    fi={j:k for k,i in enumerate(free_indices)for j in (i,J[i])}
    assert len(free_indices)==28
    for lab,(r,F,o,stab,Q) in enumerate(R):
        tgt=((1<<66)-1)^F
        target=sum(1<<fi[i]for i in free_indices if tgt>>i&1)
        assert target.bit_count()==24
        ids={m:i for i,(x,y)in enumerate(Q)for m in (x,y)}
        print(lab,target,o,len(stab),len(Q))
        for x,y in Q:
            z=[(v-4)//2 for i,(u,v)in enumerate(E)if u==0 and x>>i&1]
            assert len(z)==1 and 0<=z[0]<4
            key=sum(1<<fi[i]for i in free_indices if (x|y)>>i&1)
            assert key.bit_count()==6
            print(z[0],key)
        for T in stab:
            p=tuple(ids[act(m,T)]for m,_ in Q)
            assert len(set(p))==len(p)
            print(*p)
def decode(path):
    A,_,_,R=classify()
    for line in open(path):
        lab,*steps=map(int,line.split());assert len(steps)==4
        inv,_,_,_,S=R[lab]
        F=tuple(sorted(tuple(A[i]for i in inv)+tuple(m for i in steps for m in S[i])))
        assert len(F)==11
        assert sorted(e for M in F for e in bits(M))==list(range(66))
        print(lab,*(u for M in F for e in bits(M)for u in E[e]))
if __name__=='__main__':
    if len(sys.argv)==1:emit()
    else:decode(sys.argv[1])
