from collections import Counter
from fractions import Fraction as F
from itertools import product

def check_cube(n):
    one_tag,bad_tag=0,1
    K0,K1=0,1
    def oracle(bits):
        ans = [(one_tag, K1 if bits[0] else K0)]
        for b in bits[1:]:
            ans.append((one_tag, K1) if b else (bad_tag,K0))
        return [k for tag,k in ans if tag==one_tag]
    s=0
    for x in product((0,1),repeat=n):
        allowed = oracle(x)
        assert allowed
        accept = int(set(allowed)=={K0})
        assert bool(accept) == (not any(x))
        s += (-1)**(n-sum(x)) * accept
    assert abs(s)==1
for n in range(1,13):
    check_cube(n)

p128,pk=F(1,2**128),F(1,2**256)
def reject(d, n=4, u=pk):
    return 1-(1-F(1,2**d)*(1-u))**(n-1)
assert reject(130) <= p128 < reject(129)
assert reject(136) <= p128 < reject(128)
assert (4*1088+32+16, 4*1088+32+17, 4*1088+64)==(4400,4401,4416)

# Explicit GF(16)=F2[x]/(x^4+x+1), with four evaluation points in F4.
def mul(a,b):
    z=0
    for _ in range(4):
        if b&1: z^=a
        b>>=1; a<<=1
        if a&16: a^=19
    return z
T=[[mul(a,b) for b in range(16)] for a in range(16)]
def power(a,n):
    r=1
    for _ in range(n): r=T[r][a]
    return r
def trace(v):
    return power(v,4)^v
S=[z for z in range(16) if power(z,4)==z]
assert len(S)==4 and {trace(z) for z in range(16)}==set(S)
def eval_poly(p,x):
    v=0
    for c in reversed(p): v=T[v][x]^c
    return v
from itertools import combinations
forms=[]
for i in range(4):
    p=[1]
    for j,x in enumerate(S):
        if i!=j:
            r=[0]*(len(p)+1)
            for k,z in enumerate(p):
                r[k]^=T[x][z]
                r[k+1]^=z
            p=r
    forms.append(p)
    assert p[-1]==1
    assert p[2]==S[i]
assert all(sum(eval_poly(P,x)==0 for x in S)==3 for P in forms)

compared=0
noninjective=0
u=F(1,8)
tag_alphabet=4
lines=Counter()
for low2,top,a in product(product(range(16),repeat=2),range(16),range(1,16)):
    full=(*low2,top,a)
    y=tuple(eval_poly(full,x) for x in S)
    candidates=[]
    for i,P in enumerate(forms):
        new=tuple(full[j]^T[a][P[j]] for j in range(3))
        assert sum(yj!=eval_poly(new,x) for x,yj in zip(S,y))==1
        assert y[i]!=eval_poly(new,S[i])
        candidates.append(new)
    assert len({p[-1] for p in candidates})==4
    colours=[trace(p[-1]) for p in candidates]
    assert len(set(colours))==(1 if trace(a)==0 else 4)
    noninjective += len(set(colours))==1
    for i,j in combinations(range(4),2):
        places=tuple(y[k] for k in range(4) if k not in (i,j))
        lines[i,j,places]+=int(colours[i]==colours[j])
    compared +=1
assert compared==16**3*15
assert F(noninjective,compared)==F(16//tag_alphabet-1,16-1)==F(1,5)
assert len(lines)==6*16**2 and set(lines.values())=={16*3}
assert F(noninjective,compared)*(1-u**3)==F(511,2560)

# Balanced occupancies minimize ordered collision counts for all small N,K.
def comps(n,k):
    if k==1:
        yield (n,)
        return
    for v in range(n+1):
        for t in comps(n-v,k-1):
            yield (v,)+t
cases=0
for n in range(2,12):
    for k in range(1,6):
        q,r=divmod(n,k)
        bound=r*(q+1)*q+(k-r)*q*(q-1)
        vals=[]
        for row in comps(n,k):
            vals.append(sum(x*(x-1) for x in row))
            cases+=1
        assert min(vals)==bound
for n in range(2,10):
    for m in range(1,n+1):
        for u in [F(0),F(1,8),F(1,2),F(7,8)]:
            assert 1-u**(m-1) >= F(m-1,n-1)*(1-u**(n-1))
print("PASS 8190 Boolean oracle tables and all spike mixed differences; exact 129/130 and 16/17-byte thresholds.")
print(f"PASS {compared} GF(16) received noncodewords and {len(lines)} balanced ordered-pair pencils; exact optimum 511/2560 for eight key values.")
print(f"PASS {cases} occupancy vectors and exact secant controls.")
