from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from collections import Counter
from math import floor, lcm

def partitions(m):
    for mask in range(1 << (m-1)):
        edges = [0] + [i for i in range(1,m) if mask >> (i-1) & 1] + [m]
        yield list(zip(edges,edges[1:]))

def rank(rows, p=17):
    piv = {}
    for v in rows:
        row = list(v)
        for i in sorted(piv):
            x = row[i]
            if x:
                row = [(a - x*b) % p for a,b in zip(row,piv[i])]
        i = next((i for i,a in enumerate(row) if a), None)
        if i is not None:
            piv[i] = [(a*pow(row[i],-1,p)) % p for a in row]
    return len(piv)

def share_rows(n, thresholds, roster, blocks, p=17):
    widths_tokens = [None] * len(roster)
    worker = [[] for _ in range(n)]
    d = 1  # secret coordinate; every later coordinate is independent randomness
    for s,end in blocks:
        t = thresholds[end-1]
        marker = {d:1}
        d += t
        def evaluate(x):
            return {0:1, d-t:p-1, **{d-t+h:pow(x,h,p) for h in range(1,t)}}
        for i in range(n):
            worker[i].append(evaluate(i+1))
        for j in range(s,end):
            widths_tokens[j] = [marker]+[evaluate(n+1+r) for r in range(t-thresholds[j])]
    assert n + max(t-s for t in thresholds for s in thresholds) < p
    gate = []
    ranges = []
    for (c,nj),tok in zip(roster,widths_tokens):
        inds = list(range(n+len(gate), n+len(gate)+nj))
        ranges.append(inds)
        gate.extend([] for _ in range(nj))
        for const in tok:
            for i,y in enumerate(range(1,nj+1)):
                gate[inds[i]-n].append({**const,**{d+h-1:pow(y,h,p) for h in range(1,c)}})
            d += c-1
    return [[tuple(v.get(i,0) for i in range(d)) for v in vals] for vals in worker+gate],ranges,d

def test_coalitions():
    count=0
    fixtures = [(3,[1,2,3],[(1,1)]*3),
                (4,[1,2,4],[(2,3),(1,1),(2,2)]),
                (5,[2,3,5],[(1,2),(2,2),(1,1)]),
                (5,[1,2,3,5],[(1,1)]*4)]
    for n,t,roster in fixtures:
        for blocks in partitions(len(t)):
            rows,inds,d=share_rows(n,t,roster,blocks)
            expected=[len(blocks)]*n
            for j,(_,nj) in enumerate(roster):
                (_,e)=next((s,e) for s,e in blocks if s<=j<e)
                expected += [1+t[e-1]-t[j]]*nj
            assert [len(r) for r in rows]==expected
            assert [rank(r) for r in rows]==expected
            secret=(1,)+(0,)*(d-1)
            for mask in range(1<<len(rows)):
                coal=[r for i,rs in enumerate(rows) if mask>>i&1 for r in rs]
                k=(mask & ((1<<n)-1)).bit_count()
                want=any(k>=tj and sum(mask>>x&1 for x in inds[j])>=cj
                         for j,(tj,(cj,_)) in enumerate(zip(t,roster)))
                assert (rank(coal+[secret])==rank(coal)) == want
                count += 1
    return count

def test_rounding():
    count=0
    for m,den in product(range(1,6), range(1,6)):
        t=[i*(i+1)//2+1 for i in range(m)]
        for ints in combinations_with_replacement(range(3*den+1),m):
            z=[F(1)+F(x,den) for x in reversed(ints)]
            cuts=sorted({F(0),F(1)} | {(-v)%1 for v in z})
            mass=Counter()
            for lo,hi in zip(cuts,cuts[1:]):
                u=(lo+hi)/2
                labels=[floor(x+u) for x in z]
                edges=[0]+[i for i in range(1,m) if labels[i]!=labels[i-1]]+[m]
                mass[tuple(zip(edges,edges[1:]))]+=hi-lo
            assert sum(mass.values())==1
            assert sum(w*len(s) for s,w in mass.items())<=1+z[0]-z[-1]
            for j in range(m):
                e=lambda pt:next(e for s,e in pt if s<=j<e)
                actual=sum(w*(1+t[e(p)-1]-t[j]) for p,w in mass.items())
                wanted=1+sum((t[k]-t[k-1])*max(0,1+z[k]-z[j]) for k in range(j+1,m))
                assert actual == wanted
                for k in range(j,m):
                    assert sum(w for p,w in mass.items() if k<e(p)) == max(0,1+z[k]-z[j])
            count+=1
    return count

def test_equal_cap():
    # Four-stripe packing: enumerate independently all partition multiplicities.
    t=[12,13,14]
    data=[(len(s),*(1+t[next(e for a,e in s if a<=j<e)-1]-t[j] for j in range(3)))
          for s in partitions(3)]
    totals=[]
    for xs in product(range(5),repeat=4):
        if sum(xs)==4:
            totals.append(tuple(sum(xs[k]*data[k][j] for k in range(4)) for j in range(4)))
    assert min(map(max,totals))==7 and (7,7,7,4) in totals
    h=67*(1088+16)
    opt=h+8*(64*7+7+7+4)
    sep=h+32*(64*3+3)
    assert (h,opt,sep,sep-opt)==(73968,77696,80208,2512)
    return len(totals)

if __name__=="__main__":
    print("coalition rank cases:",test_coalitions())
    print("exact rational rounding fixtures:",test_rounding())
    print("four-stripe multiplicity controls:",test_equal_cap())
    print("PASS exact role caps, example entropy-width and same-wrap wire counts")
