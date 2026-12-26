"""Literal 10-state bit paths vs. independent token pairs and exact minima."""
from itertools import product
from math import comb

ADJ = [
    ((0, 1, 4), (6,)), ((1, 5), ()), ((2,), (7,)), ((3, 5), (8,)),
    ((4,), (9,)), ((5,), (5,)), ((0, 2, 4), (0, 3)), ((2, 5), ()),
    ((3, 5), (3, 5)), ((4,), (4, 5)),
]
def advance(row, bit, table=ADJ):
    result = [0] * len(table)
    for i, x in enumerate(row):
        for j in table[i][bit]:
            result[j] += x
    return result

def parse(w):
    t = []
    i = 0
    while i < len(w):
        if w[i] == 0:
            t.append(0)
            i += 1
        elif i + 1 < len(w):
            t.append(1 + w[i+1])
            i += 2
        else:
            break
    return t

def pairs(t, h=1):
    ans = 0
    for i, a in enumerate(t):
        for j in range(i + 1, len(t)):
            b = t[j]
            if (a == 2 or b == 2
                or a == b == 0 and (2 not in t[i+1:j] and t[i+1:j].count(1) < h)
                or a == b == 1 and all(x < 2 for x in t[i+1:j])):
                ans += 1
    return ans

def distribute(a, s):
    q, r = divmod(a, s)
    return s * comb(q, 2) + r*q

def minimize(n):
    return min(distribute(a, b+c+1) + distribute(b, c+1) + c*(a+b) + comb(c, 2)
        for r in range(min(n, 1)+1) for c in range((n-r)//2+1)
        for b in range((n-r)//2-c+1) for a in [n-r-2*(b+c)])

def gen(w, row, n, table=ADJ):
    if n == 0:
        yield w, row
    else:
        for b in (0,1):
            yield from gen(w+(b,), advance(row,b,table), n-1, table)

if __name__ == '__main__':
    assert all(len(x)==len(set(x)) for q in ADJ for x in q)
    reachable = set()
    words = 0
    for n in range(17):
        scores = []
        for w, row in gen((), [1]+[0]*9, n):
            assert row[5] == pairs(parse(w)), (w,row)
            scores.append(row[5])
            reachable.update(i for i, v in enumerate(row) if v > 0)
            words += 1
        assert min(scores)==minimize(n) and max(scores)==comb(n,2)
        assert n<6 or min(scores)>0
    assert len(reachable)==10
    w = (0,1,0,0,1)
    row = [1]+[0]*9
    for b in w:
        row = advance(row,b)
    assert row[5]==0
    print(f"Literal DAG/token pair agreement on all {words} binary words through length 16; all 10 states reached.")
    print("Exact length minima and maxima agreed for every length 0 through 16.")
    for n in (32,64,128,256,512,1024):
        m = minimize(n)
        print(f"n={n} M(n)={m}")

    for h in (2,3,4,5):
        table = list(ADJ) + [None] * (2*(h-1))
        waits = [1] + [11+2*i for i in range(h-1)]
        for j, q in enumerate(waits):
            table[q] = ((q,5), (10+2*j,) if j+1<len(waits) else ())
            if j+1<len(waits):
                table[10+2*j] = ((waits[j+1],), ())
        checked = 0
        for n in range(13):
            for w, row in gen((), [1]+[0]*(len(table)-1), n, table):
                assert row[5] == pairs(parse(w),h), (h,w,row)
                checked += 1
        # Prove sharpness of the grouped lower bound on sampled partitions
        # with multiple outer blocks, including uneven final groups.
        for d1,d2 in product(range(1,8),repeat=2):
            starts = [(block,i) for block,d in enumerate((d1,d2))
                      for i in range(0,d,h)]
            for a in range(15):
                q,r = divmod(a,len(starts))
                allocation = {p:q+(i<r) for i,p in enumerate(starts)}
                blocks = [
                    [x for i in range(d) for x in [0]*allocation.get((block,i),0)
                     + ([1] if i+1<d else [])]
                    for block,d in enumerate((d1,d2))
                ]
                other = comb(d1-1,2)+comb(d2-1,2)+(a+d1+d2-2)
                assert pairs(blocks[0]+[2]+blocks[1],h) == other + distribute(a,len(starts))
        print(f"h={h}: {checked} literal bit words agree; 735 sharp grouped-run witnesses.")
