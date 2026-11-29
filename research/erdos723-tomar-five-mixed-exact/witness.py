from pathlib import Path
from itertools import combinations
P=range(40)

def bits(w):
    while w:
        b=w&-w; w^=b; yield b.bit_length()-1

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



L=list(map(int,Path('MIX5.txt').read_text().split()))[1:]
txt=Path('NEAR-MISS.log').read_text().splitlines()
at=txt.index('AMBIENT')
lines=[tuple(sorted(map(int,s.split())))for s in txt[at+1:at+131]]
left, *planes=map(int,txt[at+131].split()[1:])
assert len(set(lines))==130
J={}
for x in lines:
    assert len(set(x))==4
    assert all(0<=i<40 for i in x)
    B=set(x)
    for a,b in combinations(x,2):
        assert (a,b)not in J
        J[a,b]=B
assert len(J)==780
assert set(bits(left)) in list(J.values())
assert len(planes)==len(set(planes))==3
for W in map(lambda H:set(bits(H)),planes):
    assert len(W)==13 and set(bits(left))<=W
    assert all(J[a,b]<=W for a,b in combinations(sorted(W),2))
selected=[{p for p in P if L[p]>>j&1}for j in range(5)]
assert all(len(base)==13 and all(J[a,b]<=base for a,b in combinations(sorted(base),2))for base in selected)
assert all(sum(set(line)<=base for base in selected)<=2 for line in lines)
base=selected[0]
assert full_orthogonal(lines,base)
print('Mixed near miss: all thirteen independent first-point auxiliary resolutions exist; three closed subplanes share the indicated line.')
