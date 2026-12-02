from itertools import combinations_with_replacement,zip_longest
from functools import cache
from pathlib import Path

def table():
    rows=[tuple(map(int,l.split()[1:])) for l in Path('input-11.txt').read_text().splitlines()[1:]]
    def make(slots):
        p=[0,1,3,7]
        for i,(d,e) in enumerate(slots):
            p.append(((1<<d)-1)+(16 if i else 0))
            for j in range(e,4):p[j]|=1<<(4+i)
        return tuple(p)
    single=[make([(a,b)]) for a,b in combinations_with_replacement(range(5),2) if (a,b)!=(0,4)]
    pair=[make([(a,c),(b,d)]) for a,b,c,d in combinations_with_replacement(range(5),4)]
    assert len(single)==14 and len(pair)==70 and len(set(rows))==84
    assert set(rows)==set(single+pair)
    print('Independent ordered-cut catalogue agrees exactly: 14 singleton, 70 paired.')
def bits(S):
    while S:
        b=S&-S;S^=b
        yield b
def count(p,edge=None):
    p=list(p)
    if edge:
        i,j=edge;p[j]|=1<<i
    @cache
    def rec(S):
        if not S:return 1
        return sum(rec(S^b) for b in bits(S) if not (S&p[b.bit_length()-1]))
    w=rec((1<<len(p))-1);rec.cache_clear();return w
def copies():
    n=positive=chains=audited=0
    with Path('chain-all-inputs.txt').open() as aa,Path('chain-all-witnesses.txt').open() as bb:
        for l,r in zip_longest(aa,bb):
            assert l is not None and r is not None
            a,b,q,*p=map(int,l.split())
            A,B,Q,k,i,j,z,x=map(int,r.split())
            assert (a,b,q,len(p))==(A,B,Q,k)
            assert z>0
            if i==j==-1:
                assert z==1 and x==0
                assert sum(x.bit_count() for x in p)==k*(k-1)//2
                assert count(p)==1
                chains+=1
            else:
                assert 0<=i<j<k and z<=3*x<=2*z
                positive+=1
                if n%13757==0:
                    assert count(p)==z and count(p,(i,j))==x
                    audited+=1
            n+=1
    assert (n,positive,chains)==(2062947,2062867,80)
    print(f'Ordered reconciliation: {n} rows, {positive} balanced, {chains} chains.')
    print(f'Independently re-counted {audited} balanced witnesses plus all {chains} chains.')
if __name__=='__main__':
    table();copies()
