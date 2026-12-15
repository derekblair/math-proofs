"""Exact finite probability replay for ideal-share transcript moments, not a system test."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random

def case(p, D, L, b, B, seed):
    m=L+2
    V=list(product(range(p), repeat=D)); N=len(V)
    rng=Random(seed)
    policy={}
    level_limit=8 if D>1 else 7
    delta=F(4,9*2**b); theta=F(2,3)
    gamma=F(10,243*4**b); c=1-gamma
    moment_bound=(F(2,3)+c*c/3)**L
    counts=dict(leaves=0,tapes=0,subset_moments=0,low_fiber_leaves=0,likelihoods=0)
    full=tuple(tuple(range(N)) for _ in range(m))

    def node(bits, used):
        if bits not in policy:
            assert len(bits) <= level_limit
            options=[]
            for i in range(m):
                if i<2:
                    if used[i][0]<B[i]:
                        options.append((i,tuple(range(D))))
                else:
                    live=[e for e in range(D) if used[i][e]<b]
                    if live:
                        options.extend((i,(e,)) for e in live)
                        if len(live)>1: options.append((i,tuple(live)))
            if not options or len(bits)==level_limit:
                policy[bits]=None
            else:
                i,es=rng.choice(options)
                w=[rng.randrange(1,p) for _ in es]
                off=rng.randrange(p)
                # Unequal splits exercise rare scalar fibers.
                cutoff=rng.choice([1,p//2,(p+1)//2,p-1])
                mask=tuple(int((off+sum(a*v[e] for a,e in zip(w,es)))%p < cutoff) for v in V)
                z=[list(arr) for arr in used]
                for e in ((0,) if i<2 else es):
                    z[i][e]+=1
                policy[bits]=(i,mask,tuple(tuple(a) for a in z))
        return policy[bits]

    def walk(tape=None):
        init=tuple((0,)*(1 if i<2 else D) for i in range(m))
        def visit(bits, used, sets, reserve):
            op=node(bits,used)
            if op is None:
                yield bits, sets, reserve
                return
            i,mask,changed=op
            vals=(0,1) if tape is None or i>=2 else (tape[i][len(reserve[i])],)
            for bit in vals:
                z=list(sets); a=list(reserve)
                if i<2:
                    a[i]=a[i]+(bit,)
                if i>=2 or tape is None:
                    z[i]=tuple(x for x in z[i] if mask[x]==bit)
                    if not z[i]:
                        continue
                yield from visit(bits+(bit,),changed,tuple(z),tuple(a))
        yield from visit((),init,full,((),()))

    @lru_cache(None)
    def bad(sets,e):
        ans=0
        for j,ids in enumerate(sets[2:]):
            d=Counter(V[x][:e]+V[x][e+1:] for x in ids)
            small=sum(c0 for c0 in d.values() if F(c0,p)<delta)
            if F(small,len(ids))>=theta: ans |= 1<<j
        return ans

    def product_len(seq):
        m0=1
        for x in seq: m0*=len(x)
        return m0

    def canonical(bits):
        return tuple(bits[i]+(0,)*(B[i]-len(bits[i])) for i in range(2))

    viable={bits:(sets,canonical(reserve)) for bits,sets,reserve in walk()}
    counts['leaves']=len(viable)
    assert sum(product_len(sets) for sets,tape in viable.values())==N**m
    quotient=sum(product_len(sets[2:]) for sets,tape in viable.values())
    reproduced=0
    target=F(0); original_target=F(0)
    forced_reserve_states=0
    for a in product((0,1),repeat=B[0]):
        for d in product((0,1),repeat=B[1]):
            tape=(a,d); counts['tapes']+=1
            leaves=list(walk(tape))
            assert sum(product_len(sets[2:]) for bits,sets,reserve in leaves)==N**L
            forced_reserve_states+=sum(bits not in viable for bits,sets,reserve in leaves)
            for bits,sets,rs in leaves:
                if bits in viable and viable[bits][1]==tape:
                    ref,t=viable[bits]
                    assert sets[2:]==ref[2:] and t==tape
                    reproduced+=product_len(sets[2:])
            for e in range(D):
                dist=Counter()
                for bits,sets,rs in leaves:
                    k=bad(sets,e)
                    if k!=0: counts['low_fiber_leaves']+=1
                    dist[k]+=product_len(sets[2:])
                for mask in range(1<<L):
                    mass=F(sum(w for k,w in dist.items() if k&mask==mask),N**L)
                    assert mass<=F(2,3)**mask.bit_count()
                    counts['subset_moments']+=1
                moment=sum(F(w,N**L)*c**(2*(L-k.bit_count())) for k,w in dist.items())
                assert moment<=moment_bound
                target+=moment

    assert reproduced==quotient
    for sets,_ in viable.values():
        for e in range(D):
            original_target+=F(product_len(sets[2:]),N**L)*c**(2*(L-bad(sets,e).bit_count()))
    assert original_target<=target<=2**sum(B)*D*moment_bound

    # Check the exact divergence by convolution in the numeric field regime.
    if p>=9*2**b and D==1:
        chi=[F(0) for _ in V]
        for sets,_ in viable.values():
            R=F(product_len(sets),N**m)
            hist=[1]+[0]*(N-1)
            for ids in sets:
                h=[0]*N
                for x in range(N):
                    for y in ids:
                        h[(x+y)%N]+=hist[x]
                hist=h
            assert sum(hist)==product_len(sets)
            for x,z in enumerate(hist):
                chi[x]+=(F(z,N**(m-1))-R)**2/R
                counts['likelihoods']+=1
        assert max(chi)<=original_target
    counts['impossible_tape_leaves']=forced_reserve_states
    return counts

def two_stage_replay():
    # Generic strictly positive conditional laws, changing with history.
    R=[F(2,7),F(5,7)];Q=[F(3,7),F(4,7)]
    Rs=[[F(1,3),F(2,3)],[F(6,7),F(1,7)]]
    Qs=[[F(3,4),F(1,4)],[F(2,5),F(3,5)]]
    x=lambda r,q:sum(a*a/b for a,b in zip(r,q))-1
    left=x([R[h]*Rs[h][j] for h,j in product(range(2),repeat=2)],
           [Q[h]*Qs[h][j] for h,j in product(range(2),repeat=2)])
    right=(1+x(R,Q))*(1+max(x(r,q) for r,q in zip(Rs,Qs)))-1
    assert left<=right

if __name__=='__main__':
    total=Counter()
    for i in range(18):
        # Tiny fields first test combinatorial identities, not the large-p cap.
        args=(7,2,3,1,(2,2),901+i) if i<12 else (37,1,2,2,(2,2),901+i)
        total.update(case(*args))
    two_stage_replay()
    assert total['impossible_tape_leaves']>0 and total['low_fiber_leaves']>0
    print(dict(total))
