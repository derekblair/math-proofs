"""Independent finite controls; no network, inputs, or real key material."""
from itertools import combinations
from random import Random

Q, G, P = 8, 7, 257
GRID = tuple((r,c) for r in range(Q) for c in range(Q))

def clauses(sizes):
    for a in (0,1):
        for d in sizes:
            for deleted in combinations(range(Q),d):
                yield a, frozenset(deleted), G-d

def locator(cell, axis):
    return cell[axis]+1

def evaluate(coeff,x):
    return sum(c*pow(x,k,P) for k,c in enumerate(coeff))%P

def coef(xs,x):
    r=1
    for y in xs:
        if y!=x:
            r=r*(-y)*pow((x-y)%P,-1,P)%P
    return r

def passes(cells, config):
    return all(len({z[a] for z in cells if z[1-a] not in banned})>=t for a,banned,t in config)

def check_projection(config, grant, rng, old):
    combined=dict.fromkeys(grant,0); target=0; baseline=0
    for a,banned,t in config:
        pair=sorted(z for z in grant if z[1-a] not in banned)[:t]
        xs=[locator(z,a) for z in pair]
        assert len(set(xs))==t
        data=[rng.randrange(P) for _ in range(t)]
        terms=[coef(xs,x)*evaluate(data,x)%P for x in xs]
        assert sum(terms)%P==data[0]
        for z,h in zip(pair,terms):
            combined[z]=(combined[z]+h)%P
        target=(target+data[0])%P
        baseline+=t
    assert baseline==old and len(combined)==7 and sum(combined.values())%P==target

rng=Random(20261130)
configs=(tuple(clauses((1,))),tuple(clauses((0,2))))
# Full pre-projection state can authorize a genuinely non-matching side case.
offscope={z for z in GRID if z[0]<3 or z[1]<3}
assert all(passes(offscope,config) for config in configs)
# A wider, actual minority-one stale case remains private only in the broader construction.
broader={z for z in GRID if z[0]<3 or z[1]<2}|{(3,2)}
assert passes(broader,configs[0]) and not passes(broader,configs[1])
paired=0
for _ in range(1024):
    rook=tuple(sorted(zip(rng.sample(range(Q),G),rng.sample(range(Q),G))))
    for config,old in zip(configs,(96,294)):
        check_projection(config,rook,rng,old)
        assert all(not passes(set(rook)-{z},config) for z in rook)
        paired+=1

# Every disjoint pair can be the middle edge of an actual promised P4 minor.
middle=0
for b,c in combinations(GRID,2):
    if b[0]==c[0] or b[1]==c[1]:
        continue
    u=next(i for i in range(Q) if i not in (b[1],c[1]))
    a,d=(c[0],u),(b[0],u)
    ordered=(a,b,c,d)
    outside_r=[i for i in range(Q) if i not in (b[0],c[0])]
    outside_c=[i for i in range(Q) if i not in (b[1],c[1],u)]
    ctx=set(zip(outside_r,outside_c))
    assert len(ctx)==G-2
    for i,j in combinations(range(4),2):
        x,y=ordered[i],ordered[j]
        disjoint=x[0]!=y[0] and x[1]!=y[1]
        assert disjoint==(j==i+1)
        for config in configs:
            assert passes(ctx|{x,y},config)==disjoint
        if not disjoint:
            # One faulty line accommodates the pair, 4 unacked parallel
            # context rows and 1 individual spill accommodate the context.
            assert len({z[0] for z in ctx})==4+1
    middle+=1
assert middle==1568
print(f'PROJECTION-CONTROLS-PASS cases={paired} actual-scope-P4-middle-pairs={middle}')


# Ramp controls: interpolation of secret coefficients and difference masking:
# alter every high coefficient, then find low-degree offsets that reproduce
# exactly the original view on the selected protected evaluation indices.
def interpolate(xs, ys):
    out=[0]*len(xs)
    for x,z in zip(xs,ys):
        polynomial=[1]
        denom=1
        for y in xs:
            if y==x:
                continue
            polynomial=[((-y)*(polynomial[k] if k<len(polynomial) else 0)
                         +(polynomial[k-1] if k else 0))%P
                        for k in range(len(polynomial)+1)]
            denom=denom*(x-y)%P
        if xs:
            out=[(u+v*z*pow(denom,-1,P))%P for u,v in zip(out,polynomial)]
    return out

ramp_runs=0
for total,private in [(8,6),(64,41)]:
    xs=list(range(1,total+1)); k=total-private
    for _ in range(32):
        old=[rng.randrange(P) for _ in xs]
        new=[rng.randrange(P) for _ in range(k)]
        view=rng.sample(xs,private)
        prior=[evaluate(old,x) for x in view]
        delta=[(v-evaluate([0]*private+new,x))%P for x,v in zip(view,prior)]
        updated=interpolate(view,delta)+new
        assert [evaluate(updated,x) for x in view]==prior
        assert interpolate(xs,[evaluate(updated,x) for x in xs])==updated
        ramp_runs+=1
assert ramp_runs==64
print(f'RAMP-CONTROLS-PASS cases={ramp_runs}')
