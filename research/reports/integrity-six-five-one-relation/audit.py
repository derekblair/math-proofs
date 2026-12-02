from functools import cache
from pathlib import Path
from subprocess import run
import random
import sys

def bits(mask):
    while mask:
        bit=mask&-mask
        mask^=bit
        yield bit.bit_length()-1

def relations(a,b,mid):
    upper=list(bits(a)); lower=list(bits(b))
    pred=[0]*(5+len(upper)+len(lower)+mid)
    pred[1]=1
    for i,s in enumerate(upper,5):
        pred[i]=s
    for i,s in enumerate(lower,5+len(upper)):
        for j in bits(s):
            pred[j]|=1<<i
    if mid:
        pred[-1]=1
        pred[1]|=1<<(len(pred)-1)
    return pred

def count(pred, comparison=None):
    pred=list(pred)
    if comparison:
        x,y=comparison
        pred[y]|=1<<x
    @cache
    def f(S):
        if not S:
           return 1
        return sum(f(S^(1<<i)) for i in bits(S) if not (S & pred[i]))
    v=f((1<<len(pred))-1)
    f.cache_clear()
    return v

if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='unresolved':
        n=0
        for p in sorted(Path('.').glob('unresolved-*.txt')):
            for row in p.read_text().splitlines():
                a,b,m=map(int,row.split())
                pred=relations(a,b,m)
                Z=count(pred); ans=None
                for i in range(len(pred)):
                    for j in range(i+1,len(pred)):
                        P=count(pred,(i,j))
                        if Z<=3*P<=2*Z:
                            ans=(i,j,P);break
                    if ans:break
                assert ans,(a,b,m,Z)
                print(a,b,m,len(pred),Z,*ans)
                n+=1
        print(f'{n} outside-pair audits')
        sys.exit(0)

    rng=random.Random(38587)
    fixtures={}
    for m in (0,1):
        block={}
        # Selected independent literal comparison for every side size and
        # both center flags, plus a maximum-order fixture for each flag.
        for k in range(9):
            with Path(f'fixture-{m}-{k}.txt').open() as f:
                a,b,c=map(int,f.readline().split())
                fixtures[a,b,c]=None
                for row in f:
                    a,b,c=map(int,row.split())
                    n=5+a.bit_count()+b.bit_count()+c
                    if n not in block or rng.randrange(2112)==0:
                        block[n]=(a,b,c)
        fixtures[block[max(block)]]=None
    result = run(['./evaluate','--rows'],input=''.join('%d %d %d\n'%s for s in fixtures),
                 text=True,capture_output=True,check=True)
    observed={}
    for line in result.stdout.splitlines():
        a,b,m,Z,P=map(int,line.split())
        observed[a,b,m]=Z,P
    assert observed.keys()==fixtures.keys()
    for a,b,m in fixtures:
        pred=relations(a,b,m)
        Z=count(pred);P=count(pred,(0,2))
        assert observed[a,b,m]==(Z,P),(a,b,m,Z,P,observed[a,b,m])
        print(f'n={len(pred)} masks={a},{b},{m} orders={Z} anchor02={P}')
    print(f'{len(fixtures)} independent literal ideal counts match.')
