from itertools import combinations

def reach(out, p, deleted):
    mask = (1 << len(out)) - 1 - (1 << deleted)
    seen = 1 << p
    while 1:
        add = seen
        x = seen
        while x:
            low = x & -x
            add |= out[low.bit_length() - 1]
            x -= low
        add &= mask
        if add == seen:
            return seen == mask
        seen = add

for n in range(3, 7):
    edges = list(combinations(range(n), 2))
    cases = 0
    bad = 0
    for word in range(1 << len(edges)):
        out = [0]*n
        for i, (x, y) in enumerate(edges):
            if (word >> i) & 1: x, y = y, x
            out[x] |= 1 << y
        d = max(o.bit_count() for o in out)
        for p, o in enumerate(out):
            if o.bit_count() != d: continue
            cases += 1
            successes = sum(reach(out, p, v) for v in range(n) if (o >> v) & 1)
            if n >= 4:
                assert successes >= 1 and d-successes <= 1, (n, word, p, d, successes)
            bad += successes == 0
    if n == 3: assert bad == 6
    print(n, 'tournaments', 1 << len(edges), 'maximum root cases', cases, 'without good deletion', bad)
for k in range(1, 40):
    for m in range(2, 150):
        for I in ((k+1)*m-2, (k+2)*m-3):
            b = 2*I
            assert max(2*I+b,I+b+b//2) == 4*I
print('LINEAR-HUB-ARITHMETIC-AND-ROOT-CREDIT-CONTROL-PASS')
