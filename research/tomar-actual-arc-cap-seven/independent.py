"""Second exact ambient/orthogonal-cap replay, standard Python, no other source."""
from collections import Counter
from itertools import combinations

# Each atom is the bitset of the eight selected planes containing that point.
CHARTS = {
    "C8": [0,0,0,0,17,33,65,129,18,34,66,130,20,36,68,132,24,40,72,136,7,11,13,14,112,176,208,224,51,195,60,204,85,165,90,170,153,105,150,102],
    "A8": [0,0,1,2,4,8,16,32,64,128,3,12,48,192,84,164,88,168,145,97,146,98,69,133,74,138,25,41,22,38,15,83,163,53,201,198,58,156,108,240],
    "MIX": [0,0,0,1,2,4,8,17,34,68,136,48,80,144,96,160,192,22,26,28,37,41,44,67,73,74,131,133,134,15,51,85,153,225,102,170,210,204,180,120],
}
P = range(40)
PAIRS = list(combinations(P, 2))
PID = {p:i for i,p in enumerate(PAIRS)}
FULL = (1 << 780) - 1

def bits(w):
    while w:
        b=w&-w;w-=b
        yield b.bit_length()-1

def line_census(labels, key):
    rows=[]; bins=[[]for _ in PAIRS]
    for q in combinations(P,4):
        incidence=[sum(bool(labels[x]&1<<i)for x in q)for i in range(8)]
        if any(x not in (1,4)for x in incidence) or incidence.count(4)>2:
            continue
        if key=="C8" and 28 in q and sum(labels[x]==0 for x in q)==2 and q[:2]!=(0,1):
            continue
        ep=[PID[p]for p in combinations(q,2)]
        row=len(rows)
        rows.append((sum(1<<x for x in ep),q))
        for x in ep:bins[x].append(row)
    return rows,bins

def cover(rows,bins,w,partial):
    if not w:
        yield [rows[i][1]for i in partial]
        return
    # Reverse-pair tie-breaking unlike the first ambient enumeration.
    viable=None
    for i in reversed(tuple(bits(w))):
        live=[j for j in bins[i]if rows[j][0]&w==rows[j][0]]
        if not live:return
        if viable is None or len(live)<len(viable):
            viable=live
            if len(live)==1:break
    for j in viable:
        yield from cover(rows,bins,w^rows[j][0],partial+[j])

def full_orthogonal(lines, base):
    on=[set(t)for t in lines if set(t)<=base]
    assert len(on)==13
    off={p:i for i,p in enumerate(sorted(set(P)-base))}
    def unpack(t):
        r,=set(t)&base
        return r, sum(1<<off[p]for p in t if p!=r)
    records=[unpack(t)for t in lines if len(set(t)&base)==1]
    assert len(records)==117
    for L in on:
        role={p:i for i,p in enumerate(sorted(base-L))}
        triples=[(1<<role[r],u)for r,u in records if r in role]
        assert len(triples)==81
        bypoint=[[]for _ in off]
        byblock=[[]for _ in triples]
        for t,(_,v) in enumerate(triples):
            for i in bits(v):bypoint[i].append(t)
        def trans(v, r, w):
            if not v:
                for t in bits(w):byblock[t].append(w)
                return
            i=(v&-v).bit_length()-1
            for t in bypoint[i]:
                a,b=triples[t]
                if not r&a and v&b==b:trans(v^b,r|a,w|1<<t)
        trans((1<<27)-1,0,0)
        def orth(w):
            if not w:return True
            i=(w&-w).bit_length()-1
            return any(w&q==q and orth(w^q) for q in byblock[i])
        if not orth((1<<81)-1):
            return False
    return True

def breaks_global(lines):
    spans={p:sum(1<<t for t in q) for q in lines for p in combinations(q,2)}
    assert len(spans)==780
    multiplicity=Counter()
    found=set()
    for a,b,c in combinations(P,3):
        bc=spans[b,c]
        if bc>>a&1:continue
        Z=0
        for i in bits(bc):Z|=spans[min(i,a),max(i,a)]
        assert Z.bit_count()==13
        if Z in found:continue
        if any(spans[p]&Z!=spans[p]for p in combinations(bits(Z),2)):continue
        found.add(Z)
        for k in {spans[p]for p in combinations(bits(Z),2)}:
            multiplicity[k]+=1
            if multiplicity[k]>=3:return True
    return False

expected={"C8":(1568,4), "A8":(16,2), "MIX":(360,6)}
for name,labs in CHARTS.items():
    assert all(sum(bool(x&1<<i)for x in labs)==13 for i in range(8))
    rows,bins=line_census(labs,name)
    n=k=0
    for lines in cover(rows,bins,FULL,[]):
        n+=1
        assert len(lines)==130
        if not full_orthogonal(lines,{x for x in P if labs[x]&1}):continue
        k+=1
        assert breaks_global(lines), (name,lines)
    assert (n,k)==expected[name]
    print(name, len(rows), n, k, "no solutions to both necessary gates",flush=True)
