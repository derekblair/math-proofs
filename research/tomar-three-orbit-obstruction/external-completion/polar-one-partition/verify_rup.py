from pathlib import Path
from sys import argv

def check(dimacs,proof):
    with open(dimacs) as f:
        p,cnf,n,m=f.readline().split()
        assert (p,cnf)==('p','cnf')
        n,m=int(n),int(m)
        D={}
        for i,line in enumerate(f,1):
            row=list(map(int,line.split()))
            assert row and row[-1]==0 and all(0<abs(x)<=n for x in row[:-1])
            D[i]=row[:-1]
        assert len(D)==m
    num=0
    for line in open(proof):
        s=line.split(); assert len(s)>=3 and s[-1]=='0'
        i=int(s[0]); num+=1
        if s[1]=='d':
            for j in map(int,s[2:-1]): D.pop(j,None)
            continue
        k=s.index('0',1)
        C=list(map(int,s[1:k]))
        hs=list(map(int,s[k+1:-1]))
        assert i not in D and hs and all(0<abs(x)<=n for x in C)
        assert all(0<j<i and j in D for j in hs)
        A=set(-x for x in C)
        assert len(A)==len(C) and not any(-x in A for x in A)
        for j,h in enumerate(hs):
            H=D[h]
            assert not any(x in A for x in H), (i,h)
            unassigned=[x for x in H if -x not in A]
            if not unassigned:
                assert j==len(hs)-1
                break
            assert len(unassigned)==1
            x=unassigned[0]; assert -x not in A
            A.add(x)
        else:
            raise AssertionError(('no conflict',i))
        if not C:
            print(f'PASS RUP refutation of {n} variables / {m} clauses, empty at step {num} (ID {i})')
            return
        D[i]=C
    raise AssertionError('no empty clause')

if __name__=='__main__':
    check(*argv[1:])
