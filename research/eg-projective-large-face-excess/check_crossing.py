from itertools import combinations

def link(u, v):
    return (u-v) % 6 in (1, 5)

def alternate(p, q):
    a, b = p
    c, d = q
    return len(set(p+q)) == 4 and ((a < c < b) != (a < d < b))

counts = {}
for n in (5, 6):
    total = blocked = 0
    for H in combinations(range(6), n):
        chords = [p for p in combinations(H, 2) if not link(*p)]
        triples = [(a,b,c) for a,b in combinations(H,2) if link(a,b)
                   for c in H if c not in (a,b) and
                   not (link(a,c) or link(b,c))]
        for mask in range(1 << len(chords)):
            E = {p for j,p in enumerate(chords) if mask >> j & 1}
            total += 1
            if all(tuple(sorted((a,c))) in E or tuple(sorted((b,c))) in E
                   for a,b,c in triples):
                blocked += 1
                assert any(alternate(p,q) for p,q in combinations(E,2))
    counts[n] = (total, blocked)
assert counts == {5:(384,126), 6:(512,80)}
print("all 896 exact link cases passed; 206 blocked local patches force crossings")
for R in range(41):
    for B in range(R+1):
        P = 6+R
        H_low = (5*P+R+6*B)//2
        assert 2*(P+B+H_low+(9+R)-1) <= 58+18*R
        assert 2*(P+B+H_low-1) <= 40+16*R
print("curvature and neighborhood coefficient arithmetic passed")
