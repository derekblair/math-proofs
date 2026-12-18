"""Exact synthetic controls for nested-threshold erasure certificates."""
from collections import Counter
from itertools import combinations, product
from random import Random


def qualified(counts, thresholds, outer):
    return sum(x >= s for x, s in zip(counts, thresholds)) >= outer


def cheapest_resurrection(thresholds, counts, outer):
    return sum(sorted(max(0, s - x) for s, x in zip(thresholds, counts))[:outer])


def optimum(sizes, thresholds, outer, fraud, available_costs):
    """Return a minimum cost and per-region receipt counts, or None."""
    n = len(sizes)
    costs = [sorted(a) for a in available_costs]
    answer = None
    for z in range(1, max(thresholds) + 1):
        target = (n - outer) * z + fraud + 1
        if target > n * z:
            continue
        dp = {0: (0, ())}
        for m, s, prices in zip(sizes, thresholds, costs, strict=True):
            options = [(0, 0, 0)]
            acc = 0
            for j, price in enumerate(prices, 1):
                acc += price
                d = j - (m - s)
                if d > 0:
                    options.append((min(z, d), acc, j))
                    if d >= z:
                        break
            nxt = {}
            for prev, (paid, route) in dp.items():
                for contribution, option_cost, j in options:
                    state = min(target, prev + contribution)
                    new = (paid + option_cost, route + (j,))
                    if state not in nxt or new < nxt[state]:
                        nxt[state] = new
            dp = nxt
        if target in dp and (answer is None or dp[target] < answer):
            answer = dp[target]
    return answer


def brute_counts(sizes, thresholds, outer, fraud, available_costs):
    """Independent oracle: enumerate every receipt count and every zone set."""
    costs = [sorted(x) for x in available_costs]
    ans = None
    groups = list(combinations(range(len(sizes)), outer))
    for jobs in product(*(range(len(x) + 1) for x in costs)):
        live = [m - x for m, x in zip(sizes, jobs)]
        # Literal Cartesian expansion of all false-receipt counts is unnecessary
        # here: separately require every zone subset to need too many.
        if min(sum(max(0, thresholds[i] - live[i]) for i in g)
               for g in groups) <= fraud:
            continue
        price = sum(sum(a[:j]) for a, j in zip(costs, jobs))
        result = price, jobs
        if ans is None or result < ans:
            ans = result
    return ans


def brute_masks(sizes, thresholds, outer, fraud, flags_cost):
    """Enumerate actual receipt and false subsets, not count abstractions."""
    zone = tuple(i for i, m in enumerate(sizes) for _ in range(m))
    eligible = [i for i, w in enumerate(flags_cost) if w is not None]
    best = None
    for bits in range(1 << len(eligible)):
        E = [j for i, j in enumerate(eligible) if bits >> i & 1]
        total = sum(flags_cost[j] for j in E)
        if best is not None and total >= best:
            continue
        live = list(sizes)
        for j in E:
            live[zone[j]] -= 1
        safe = True
        for k in range(min(fraud, len(E)) + 1):
            for F in combinations(E, k):
                seen = live[:]
                for j in F:
                    seen[zone[j]] += 1
                if qualified(seen, thresholds, outer):
                    safe = False
                    break
            if not safe:
                break
        if safe:
            best = total
    return best


def symmetric_formula(r, m, s, t, b, force_all=False):
    best = None
    for u in (0,) if force_all else range(t):
        h, n = t-u, r-u
        M = max(h, b+1)
        ceiling = (M + h - 1)//h
        if ceiling <= s:
            cost = n*(m-s) + M + (n-h)*ceiling
            if best is None or cost < best:
                best = cost
    return best


def privacy_check():
    # Three outer evaluations at 1,2,3 (threshold 2); local thresholds
    # (2,1,2) over GF(5), two leaves per zone. Exhaust all independent slopes.
    q, thresholds, outer = 5, (2, 1, 2), 2
    roster = list(product(range(q), repeat=3))
    for mask in range(64):
        idx = [i for i in range(6) if mask >> i & 1]
        counts = [sum(i//2 == j for i in idx) for j in range(3)]
        distributions = []
        for secret in range(q):
            c = Counter()
            for a, b, d in roster:
                rows = ((secret+a+b)%q, (secret+a+2*b)%q,
                        (secret+2*a)%q, (secret+2*a)%q,
                        (secret+3*a+d)%q, (secret+3*a+2*d)%q)
                c[tuple(rows[i] for i in idx)] += 1
            distributions.append(c)
        if qualified(counts, thresholds, outer):
            for p, q2 in combinations(distributions, 2):
                assert not (p.keys() & q2.keys())
        else:
            assert all(x == distributions[0] for x in distributions)


def tree_cost_profile(tree, D):
    """Each leaf is a nonnegative receipt cost or None (not eligible)."""
    if not isinstance(tree, tuple):
        return [0] + ([tree] if D else []) + [None]*max(0,D-1)
    t, children = tree
    n = len(children)
    assert 1 <= t <= n
    sub = [tree_cost_profile(c,D) for c in children]
    result = [0] + [None]*D
    for z in range(1,D+1):
        dp = {0: 0}
        for costs in sub:
            nxt = {}
            for subtotal, paid in dp.items():
                for d in range(z+1):
                    price = costs[d]
                    if price is None:
                        continue
                    k, v = subtotal+d, paid+price
                    if k not in nxt or v < nxt[k]:
                        nxt[k] = v
            dp = nxt
        for total, paid in dp.items():
            bound = min(D, total-(n-t)*z)
            for d in range(1,bound+1):
                if result[d] is None or paid < result[d]:
                    result[d] = paid
    return result


def brute_tree_cost_profile(tree, D):
    """Mask truth-table oracle supporting repeated anonymous prices, not leaves."""
    costs = []
    def index(x):
        if not isinstance(x, tuple):
            costs.append(x)
            return len(costs)-1
        t, children = x
        return (t, [index(z) for z in children])
    indexed = index(tree)
    n = len(costs)
    def accepts(x,mask):
        if type(x) is int:
            return mask >> x & 1
        t, children = x
        return sum(accepts(z,mask) for z in children)>=t
    Q = [mask for mask in range(1<<n) if accepts(indexed,mask)]
    result = [0]+[None]*D
    for E in range(1<<n):
        picked = [j for j in range(n) if E >> j & 1]
        if any(costs[j] is None for j in picked):
            continue
        needed = min((E & q).bit_count() for q in Q)
        cost = sum(costs[j] for j in picked)
        for d in range(1,min(needed,D)+1):
            if result[d] is None or cost<result[d]:
                result[d]=cost
    return result


def random_tree(rng, leaves):
    if leaves == 1:
        return rng.choice([None,0,1,2,3,8])
    parts = sorted(rng.sample(range(1,leaves),rng.randint(1,min(3,leaves-1))))
    sizes = [b-a for a,b in zip([0]+parts,parts+[leaves])]
    return (rng.randint(1,len(sizes)),[random_tree(rng,s) for s in sizes])

def main():
    rng = Random(312261217)
    count_controls = 0
    for _ in range(2400):
        r = rng.randint(1, 5)
        m = [rng.randint(1, 5) for _ in range(r)]
        s = [rng.randint(1, x) for x in m]
        t, B = rng.randint(1,r),rng.randint(0,8)
        w = [[rng.randint(0, 7) for _ in range(rng.randint(0,x))] for x in m]
        got, expected = optimum(m,s,t,B,w), brute_counts(m,s,t,B,w)
        assert (None if got is None else got[0]) == (None if expected is None else expected[0])
        if got is not None:
            cost, counts = got
            assert cost == sum(sum(sorted(a)[:k]) for a, k in zip(w,counts))
            assert cheapest_resurrection(s,[x-y for x,y in zip(m,counts)],t) > B
        count_controls += 1
    for _ in range(150):
        r=rng.randint(1,4); m=[rng.randint(1,3) for _ in range(r)]
        s=[rng.randint(1,x)for x in m];t=rng.randint(1,r);b=rng.randint(0,4)
        lc=[[rng.choice((None,1,2,3)) for _ in range(x)]for x in m]
        got=optimum(m,s,t,b,[[y for y in x if y is not None]for x in lc])
        expected=brute_masks(m,s,t,b,[y for x in lc for y in x])
        assert (None if got is None else got[0]) == expected
    formula_controls=0
    for r in range(1,8):
        for m in range(1,6):
            for s in range(1,m+1):
                for t in range(1,r+1):
                    for b in range(t*s+2):
                        got=optimum([m]*r,[s]*r,t,b,[[1]*m for _ in range(r)])
                        assert (None if got is None else got[0]) == symmetric_formula(r,m,s,t,b)
                        formula_controls+=1
    privacy_check()
    m,s=[4]*6,[2]*6
    fixture = optimum(m,s,3,3,[[1]*4 for _ in m])
    assert fixture[0]==20 and symmetric_formula(6,4,2,3,3,True)==22
    assert brute_counts(m,s,3,3,[[1]*4 for _ in m])[0]==20
    # Four affordable receipts in each of five regions; no way to target sixth.
    assert optimum(m,s,3,3,[[1]*4]*5+[[]])[0]==20
    # If only four regions can certify at all, two already qualify; one could
    # requalify with two false receipts, hence infeasible (not just costly).
    assert optimum(m,s,3,3,[[1]*4]*4+[[],[]]) is None
    print(count_controls,"mixed count cases; 150 literal lane-mask cases;",
          formula_controls,"symmetric closed-form cases; 64 exhaustive share distributions")
    print("fixture optimum",fixture,"all-regions-below-threshold minimum",22)
    tree_checks=0
    for _ in range(300):
        tree=random_tree(rng,rng.randint(1,9))
        D=rng.randint(0,6)
        assert tree_cost_profile(tree,D)==brute_tree_cost_profile(tree,D)
        tree_checks+=1
    tree=(3,[(2,[1]*4) for _ in range(6)])
    assert tree_cost_profile(tree,7)==[0,12,15,18,20,23,24,None]
    print(tree_checks,"general threshold-tree mask controls;",tree_cost_profile(tree,7))


if __name__ == "__main__":
    main()
