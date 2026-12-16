import sys

def check(big, small):
    with open(big) as F,open(small) as S:
        p,cnf,n,m=F.readline().split()
        p2,cnf2,n2,m2=S.readline().split()
        assert (p,cnf,n)==(p2,cnf2,n2)==('p','cnf',n)
        c=0
        for row in S:
            assert row.endswith('\n')
            assert any(x==row for x in F), (small, c)
            c+=1
        assert c==int(m2)
        print('PASS ordered subset of generated full CNF:',c)
check(*sys.argv[1:])
