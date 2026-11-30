"""Independent backward NFA evaluator and exact finite minimum controls."""
from itertools import product

# Order: S, P, P0, P1, Q, Qpre, Qscore0, Qscore1, R, Rpost.
EDGES = (
    ((2,3,5,6,7),()), ((2,3),()), ((2,3),(1,)), ((3,),(1,)),
    ((5,6,7),()), ((5,),(4,)), ((6,7),(8,)), ((6,7),(8,)),
    ((9,),()), ((9,),(8,)),
)
FINAL = tuple(int(i in (1,8)) for i in range(10))

def backward_count(w):
    weights = FINAL
    for bit in reversed(w):
        weights = tuple(sum(weights[v] for v in row[bit]) for row in EDGES)
    return weights[0]

def literal_formula(w):
    if not w or w[-1] != 1:
        return 0
    lengths = []
    last = -1
    for i,bit in enumerate(w):
        if bit:
            length = i - last - 1
            if length == 0:
                return 0
            lengths.append(length)
            last = i
    P,Q = 1,0
    for length in lengths:
        P *= length+1
        Q += 1 << length
    return P+Q

def minima(max_length):
    # Extend compositions by a last block of total length b >= 2.
    # Monotonicity in both costs makes dominated pairs irrelevant to all futures.
    frontiers = [[(1,0)], []]
    values = {}
    for n in range(2,max_length+1):
        options = set()
        for b in range(2,n+1):
            options.update((p*b,q+(1<<(b-1))) for p,q in frontiers[n-b])
        frontier = []
        best_q = None
        for p,q in sorted(options):
            if best_q is None or q < best_q:
                frontier.append((p,q))
                best_q=q
        frontiers.append(frontier)
        values[n] = min(p+q for p,q in frontier)
    return values

def main():
    opt = minima(160)
    total = 0
    for n in range(1,17):
        best = None
        for w in product((0,1),repeat=n):
            count = backward_count(w)
            assert count == literal_formula(w)
            if count and (best is None or count < best):
                best = count
            total += 1
        assert best == opt.get(n)
    for n in range(16,161):
        b = min(range(2,n+1),key=lambda b: abs(b*b-n*b.bit_length()))
        m = (n+b-1)//b
        small,k = divmod(n,m)
        if small < 2:
            continue
        w = tuple(i for j in range(m) for i in (0,)*(small+(j<k)-1)+(1,))
        assert len(w)==n
        assert opt[n] <= backward_count(w)==literal_formula(w)
    print(f"{total} exhaustive backward counts; exact length minima computed through 160")

if __name__ == '__main__':
    main()
