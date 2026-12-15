"""Independent alternative upper check for the two all-even rank-three quotients."""
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache

def make_M(g):
    orbit=[0]
    for v in g:orbit.extend([w^v for w in orbit])
    reps=[min(v^w for w in orbit) for v in range(256)]
    L=sorted({r for r in reps if r.bit_count()%2==0})
    R=sorted({r for r in reps if r.bit_count()%2==1})
    assert len(L)==len(R)==16
    def sign(x,j):return (-1)**((x&((1<<j)-1)).bit_count())
    def phase(seed,mask):
        s=1
        for j,a in enumerate(g):
            if (mask>>j)&1:
                for k in range(8):
                    if (seed>>k)&1:s*=sign(a,k)
                seed^=a
        return s
    M=[[0]*16 for i in range(16)]
    for i,v in enumerate(L):
        for j in range(8):
            w=v^(1<<j);u=reps[w];k=R.index(u)
            assert M[i][k]==0
            M[i][k]=sign(v,j)*phase(u,orbit.index(u^w))
    assert [sum(abs(c) for c in row) for row in M]==[8]*16
    assert all(sum(a*b for a,b in zip(M[i],M[j]))==(8 if i==j else 0)
               for i in range(16) for j in range(16))
    return M

@lru_cache(maxsize=None)
def best_abs(e,o,n):
    if not e+o:return 0 if n==0 else -1000
    parity=int(o>0)
    return max((v+best_abs(e-1+parity,o-parity,n-v*v)
                for v in range(parity,9,2) if v*v<=n),default=-1000)

def moments():
    # w≥6 gives sqrt(2)*(32-w)+w < 43; the bound decreases with w.
    assert 2*26**2<37**2
    leftovers=[]
    for l in range(3):
        for r in range(l,6-l):
            for s in range(9) if l==2 else (0,):
                o=8*l-2*s
                if r>16-(8*l-s):continue
                val=best_abs(16-r-o,o,8*(16-l))
                if val+l+r>=43:leftovers.append((l,r,s,val))
    assert leftovers==[(1,2,0,40)]
    results=[]
    for evens in combinations_with_replacement(range(0,9,2),6):
        for odds in combinations_with_replacement(range(1,9,2),8):
            if sum(evens)+sum(odds)==40 and sum(x*x for x in evens+odds)==120:
                results.append((evens,odds))
    assert results==[((2,2,2,2,4,4),(3,)*8)]

def check(M):
    nmod4=0;full=0;bad=0
    for h in range(16):
        odd=[i for i in range(16) if M[h][i]]
        even=[i for i in range(16) if not M[h][i]]
        signatures={}
        for s in product((-3,3),repeat=8):
            z=tuple(sum(M[i][j]*a for j,a in zip(odd,s)) for i in range(16))
            if z[h]:continue
            key=tuple(v%4 for v in z)
            signatures.setdefault(key,[]).append(z)
        for twos in combinations(even,4):
            # Four magnitude-two columns, two magnitude-four, two zero.
            # Their signs do not affect residue mod 4.
            key=tuple((-2*sum(M[i][j] for j in twos))%4 for i in range(16))
            opts=signatures.get(key,[])
            if not opts:continue
            rest=[j for j in even if j not in twos];nmod4+=len(opts)
            masks={};s2=tuple(2*sum(M[i][j] for j in twos) for i in range(16))
            for signs in product((-1,1),repeat=4):
                m=sum(((sum(M[i][j] for j,a in zip(twos,signs) if a<0)%2)<<i) for i in range(16))
                masks.setdefault(m,[]).append(signs)
            for fours in combinations(rest,2):
                cols=twos+fours
                s4=tuple(4*sum(M[i][j] for j in fours) for i in range(16))
                for z in opts:
                    r=tuple(a+b+c for a,b,c in zip(z,s2,s4))
                    assert all(a%4==0 for a in r)
                    m=sum(((a//4)%2)<<i for i,a in enumerate(r))
                    for signs in masks.get(m,[]):
                        for t in product((-1,1),repeat=2):
                            values=tuple(a*(2 if j<4 else 4) for j,a in enumerate(signs+t))
                            full+=1
                            if all(abs(z[i]+sum(M[i][j]*a for j,a in zip(cols,values)))==8
                                   for i in range(16) if i!=h):
                                bad+=1
    assert bad==0
    return nmod4,full
moments()
for g in ((15,51,85),(15,51,195)):
    M=make_M(g)
    print(g,check(M),check([list(r) for r in zip(*M)]))
