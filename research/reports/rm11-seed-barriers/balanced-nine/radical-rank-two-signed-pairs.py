"""Signed two-/three-sector compatibility for the remaining rank-two planes."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

root=Path(__file__).resolve().parent
S=runpy.run_path(str(root/'radical-rank-two-support-screen.py'))
O=runpy.run_path(str(root/'radical-rank-two-plane-orbits.py'))
H,F,pc=S['H'],S['F'],S['pc']
neg={k:defaultdict(set) for k in S['bank']}
neg[0][0].add(0)
def put(pos,ns):
    k=len(pos)
    support=negative=0
    for bits in range(1<<k):
        raw=k-2*(bits^ns).bit_count()
        if raw%3==0:continue
        cell=F
        for i,a in enumerate(pos):
            cell&=H[a] if bits>>i&1 else ~H[a]
        support|=cell
        if raw%3==2:negative|=cell
    neg[k][support].add(negative)
for a in range(1,64):put((0,a),2)
for a,b in combinations(range(1,64),2):put((0,a,b),0)
for a,b,c in combinations(range(1,64),3):
    for sg in (6,10,12):put((0,a,b,c),sg)
assert all(set(v)==S['bank'][k] for k,v in neg.items())
print('signed representatives',[(k,sum(map(len,v.values()))) for k,v in neg.items()],flush=True)

def coordinates(h,P):
    a,b,c,d=P
    basis=[a^b,a^c]; span={0,*basis,a^d}
    for i in range(8):
        t=1<<i
        if t not in span:
            basis.append(t);span|={p^t for p in span}
    A=[]
    for q in range(64):
        x=a
        for i,t in enumerate(basis[2:]):
            if q>>i&1:x^=t
        A.append(0 if q==0 else sum((h[x^t]==0)<<i for i,t in enumerate((0,a^b,a^c,a^d))))
    return A

def local(a):
    I=[i for i in range(4) if a>>i&1]
    return {tuple((sum(1-2*(pc(i&b)^e) for i,e in zip(I,ss))+1)%3-1 for b in (1,2,3))
        for ss in product(range(2),repeat=len(I))}
LOC=tuple(local(a) for a in range(16))
# For an ordered sector subset, group local options by support and relative signs.
@lru_cache(None)
def loc(occ,j,flags):
    out=[]
    for option in LOC[occ]:
        d=[option[k] for k in j]
        if sum((x!=0)<<i for i,x in enumerate(d))==flags:
            out.append(tuple(int(d[x]!=d[y]) for x,y in combinations(range(len(j)),2) if d[x] and d[y]))
    return tuple(sorted(set(out)))
# Across all occupancies and subsets, each relative-sign relation is
# either empty, a singleton, or all sign classes.
for occ in range(16):
    for j in (*combinations(range(3),2),tuple(range(3))):
        for flags in range(1<<len(j)):
            v=loc(occ,j,flags)
            if v:assert len(v) in (1,1<<max(0,flags.bit_count()-1)),(occ,j,flags,v)

PH=set(H+[F^x for x in H])
@lru_cache(None)
def phase_filter(where,what):
    return tuple(h for h in PH if h&where==what)

def signed_possible(A,j,K,M):
    pairs=list(combinations(range(len(j)),2))
    where=[0]*len(pairs);expected=[0]*len(pairs)
    for z,o in enumerate(A):
        flags=sum(((m>>z)&1)<<s for s,m in enumerate(M))
        # All 16 possible local sign patterns were used above.
        v=loc(o,j,flags)
        if not v:return False
        if len(v)!=1:continue
        c=0
        for pi,(p,q) in enumerate(pairs):
            if (flags>>p&1) and (flags>>q&1):
                where[pi]|=1<<z;expected[pi]|=v[0][c]<<z;c+=1
    for N in product(*(neg[k][m] for k,m in zip(K,M))):
        x=[e^((N[p]^N[q])&w) for (p,q),w,e in zip(pairs,where,expected)]
        P=phase_filter(where[0],x[0])
        if len(j)==2:
            if P:return True
        elif P:
            Q=phase_filter(where[1],x[1])
            for p in P:
                if any(((p^q)&where[2])==x[2] for q in Q):return True
    return False

def passes(A):
    W=[0]*5
    for z,a in enumerate(A):W[a.bit_count()]|=1<<z
    if not S['passes'](W,S['ks'])[0]:return set()
    B=S['allowed'](*W[:2])
    # Include triples containing zero explicitly; all known projections
    # including the zero one still constrain the local signs.
    ks=[(a,b,c) for a in (0,2,3,4) for b in (0,2,3,4,5,6,7,8,9,10,11,12)
          for c in range(b,13) if a<=b and a%2==b%2==c%2 and a+b+c<=12]
    good=set()
    for profile in ks:
        for K in set(permutations(profile)):
            j=tuple(i for i,k in enumerate(K) if k<=4)
            known=tuple(K[i] for i in j)
            if any(not B[k] for k in known):continue
            if len(j)<2:good.add(profile);break
            if any(signed_possible(A,j,known,M) for M in product(*(B[k] for k in known))):
                good.add(profile);break
    return good

if __name__=='__main__':
    for i,rows in enumerate(O['ROWS']):
        h,G=O['spectra'](rows)
        o=O['census'](rows)[2]
        tally=Counter();profiles=Counter()
        for P,n in o:
            ok=passes(coordinates(h,P));tally[bool(ok)]+=n
            for k in ok:profiles[k]+=n
            if ok:print('pass',i,P,n,sorted(ok),flush=True)
        print('summary',i,dict(tally),sorted(profiles.items()),flush=True)
