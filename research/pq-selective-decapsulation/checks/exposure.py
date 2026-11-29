"""Exact finite controls for fair-abort adaptive exposure reduction."""
from itertools import product,combinations
from math import comb
from fractions import Fraction as F

def strategy(b, n, f, secrets, coins, guess=None):
    """Toy run with adaptive requests depending on prior synthetic outputs."""
    h=coins ^ b
    req=set()
    y=(coins + 2*b)%7
    for step in range(f):
        if (y + h + step)%4==0:
            break
        choices=[i for i in range(n) if i not in req]
        j=choices[(y+h+step)%len(choices)]
        if guess is not None and j not in guess:
            return None
        req.add(j)
        # Classical outcomes of intervening hash/decap are abstract numbers.
        y=(3*y+secrets[j]+2*j+step)%11
        h=(h+secrets[j]+(step+1)*y)%8
    out=int((y+h+(b^coins))%3==0)
    missing=[i for i in range(n) if i not in req]
    padded=req.union(missing[:f-len(req)])
    assert len(padded)==f
    if guess is not None and padded!=guess:
        return None
    return out

case=traces=0
nonzero=0
for n in range(1,7):
    for f in range(n+1):
        rosters=[frozenset(C) for C in combinations(range(n),f)]
        M=len(rosters)
        assert M==comb(n,f)
        assert all(sum(i not in s for s in rosters)==comb(n-1,f) for i in range(n))
        adv=[]
        for b in (0,1):
            pn=bn=tot=0
            for secrets in product((0,1),repeat=n):
                for tape in range(4):
                    a=strategy(b,n,f,secrets,tape)
                    w=(tape+1)*(1+sum(secrets)) # nonuniform genuine outcome distribution
                    pn+=w*a; tot+=w
                    conditional=[strategy(b,n,f,secrets,tape,S) for S in rosters]
                    assert [x for x in conditional if x is not None]==[a]
                    bn+=w*sum(1 if x is None else 2*x for x in conditional)
                    traces+=1
            pA,pB=F(pn,tot),F(bn,2*M*tot)
            assert pB-F(1,2)==(pA-F(1,2))/M
            adv.append((pA,pB))
        assert adv[1][1]-adv[0][1] == (adv[1][0]-adv[0][0])/M
        nonzero+=adv[1][0]!=adv[0][0]
        case+=1
assert nonzero

# Complement-count refinement if a cap r0 is smaller than the chosen
# static roster size; and demonstrate bias if one conditions only on
# nonabort with no final padding/equalizer.
for n in range(1,8):
    for f in range(n+1):
        S=[set(s) for s in combinations(range(n),f)]
        for r in range(f+1):
            assert sum(set(range(r))<=F0 for F0 in S)==comb(n-r,f-r)
a0=a1=F(1,2)
naive_b0=F(1,2)+F(1,2)*F(3,4)*F(1,2)
naive_b1=F(1,2)*(F(1,4)+F(3,4)*F(1,2))
assert a0==a1 and naive_b0-naive_b1==F(3,8)
print('PASS',case,'finite n/f cases,',traces,
      'exact adaptive reference paths,',nonzero,'nonzero advantages; variable-length padding negative control')
