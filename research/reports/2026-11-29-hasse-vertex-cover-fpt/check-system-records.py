"""Finite indexing and arithmetic checks for PR 187. No Lean code runs here."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

model = run_path(str(Path(__file__).with_name("le-vertex-cover-fpt.py")))


def offsets(M, r):
    """Descending odometer, with each accepted block pushed on the front."""
    blocks = []
    for rank in reversed(range((M + 1)**r)):
        a = tuple(rank // (M + 1)**j % (M + 1) for j in range(r))
        if sum(a) <= M:
            blocks.insert(0, a)
    assert blocks[0] == (0,)*r
    assert len(blocks) == len(set(blocks)) == comb(M+r, r)
    assert set(blocks) == set(model["idx"](r, M))
    return blocks


@lru_cache(None)
def ranked_visits(bound, r):
    """Rank a visit by the number of later accepted odometer rounds."""
    accepted = [digits[::-1] for digits in product(range(bound, -1, -1), repeat=r)
                if sum(digits) <= bound]
    return [(len(accepted) - 1 - i, digits) for i, digits in enumerate(accepted)]


def decode(p, stride, bound, r):
    # The unary division loop repeatedly removes one complete stride.
    assert stride > 0
    rank = 0
    while p >= stride:
        p -= stride
        rank += 1
    (digits,) = [a for i, a in ranked_visits(bound, r) if rank == i]
    return p, digits


def index_checks():
    addresses = comparisons = hits = 0
    for M, r in product(range(1, 6), range(5)):
        blocks = offsets(M, r)
        cols = [(k, a) for a in blocks for k in range(M)]
        rows = [(q, a) for a in blocks if sum(a) < M for q in range(M+r)]
        assert len(cols) == len(rows)
        for p, (col, row) in enumerate(zip(cols, rows)):
            assert decode(p, M, M, r) == col
            assert decode(p, M+r, M-1, r) == row
            addresses += 2
        for i, a in ranked_visits(M, r):
            for k in range(M):
                for p, col in enumerate(cols):
                    test = p == i*M+k
                    assert test == (col == (k, a))
                    comparisons += 1
                    hits += test
    return addresses, comparisons, hits


def pair_words():
    """Model the two dispatch paths, including the live flag and table tails."""
    count = 0
    for W in [1, 2, 5, 9]:
        def word(x):
            return [(x >> i) & 1 for i in range(W)]

        for x, y, hit in product(range(-8, 9), range(-8, 9), [False, True]):
            a, first, second = word(x), [0, 1], [1, 1, 0]
            flags = [int(hit), 0, 1]
            if flags.pop(0):
                first, a = a + first, word(y)
                second, a = a + second, []
            else:
                second = a + second
                first, a = a + first, []
            assert not a and flags == [0, 1]
            assert first == word(x) + [0, 1]
            assert second == word(y if hit else x) + [1, 1, 0]
            count += 1
    return count


def entry(h, t, k, p):
    a, b = divmod(p-h, h+1)
    fits = k == 2*(p+1) if p < h else k % 2 == 1 and a <= k//2 <= h-b
    return int(fits) + t*(k+1)**(p+1)


def same_bits(xs, ys):
    """Pop both copies until the first mismatch or simultaneous exhaustion."""
    for i in range(max(len(xs), len(ys)) + 1):
        x = xs[i] if i < len(xs) else None
        y = ys[i] if i < len(ys) else None
        if x != y or x is None:
            return x == y


def unary_list(a):
    return tuple(bit for n in a for bit in (1,)*n + (0,))


def shift(xs, j):
    i = 0
    while j:
        if xs[i] == 0:
            j -= 1
        i += 1
    return xs[:i] + (1,) + xs[i:]


def paired_arithmetic():
    """Compare decoded word calculations with direct integer row scatter."""
    strings = [s for n in range(6) for s in product(range(2), repeat=n)]
    for x, y in product(strings, repeat=2):
        assert same_bits(x, y) == (x == y)
    pairs = replaced = negative = 0
    for M, r, W in product(range(1, 5), range(4), [1, 2, 7, 12]):
        h, t, v = 2, 3, 3
        blocks = offsets(M, r)
        cols = [(k, a) for a in blocks for k in range(M)]
        by_index = [decode(p, M, M, r) for p in range(len(cols))]
        ranks = {a: i for i, a in ranked_visits(M, r)}
        old = {c: (-1)**p*(2*p+1) for p, c in enumerate(cols)}
        m = [2 + k % 2 for k in range(M)]
        z = [entry(h, t, k, r) for k in range(M)]
        target = tuple(2*j-1 for j in range(r))
        modulus = 2**W
        reverse = [n % modulus for n in reversed(target)]
        bank = tuple(old[c] % modulus for c in cols) + (0, modulus-1)
        for q in range(len(cols)):
            tag, a = decode(q, M+r, M-1, r)
            dot = sum(m[k]*z[k]*old[k, a] for k in range(M))
            if tag < M:
                row = {(tag, a): 1}
                for j in range(r):
                    row[tag, model["bump"](a, j)] = -entry(h, t, tag, j)
                rhs = dot + v*z[tag]*old[tag, a]
            else:
                j = tag-M
                row = {(k, model["bump"](a, j)): m[k]*entry(h, t, k, j) for k in range(M)}
                rhs = dot*(target[j]-a[j])
            start = ranks[a]*M
            acc = 0
            for k in reversed(range(M)):
                acc = (acc + m[k]*z[k]*bank[start+k]) % modulus
            if tag < M:
                right = acc + ((v*z[tag]) % modulus)*bank[start+tag]
            else:
                j = tag-M
                delta = (reverse[r-1-j] - a[j]) % modulus
                right = acc*delta
                negative += target[j] < a[j]
            assert right % modulus == rhs % modulus
            xs = unary_list(a)
            selected = cols[(q+W) % len(cols)]
            for p, (k, b) in enumerate(by_index):
                ys, word = unary_list(b), 0
                if tag < M:
                    if tag == k:
                        if same_bits(ys, xs):
                            word = 1
                        else:
                            for j in reversed(range(r)):
                                if same_bits(ys, shift(xs, j)):
                                    word = -entry(h, t, k, j)
                elif same_bits(ys, shift(xs, tag-M)):
                    word = m[k]*entry(h, t, k, tag-M)
                ordinary = row.get(cols[p], 0)
                hit = p == ranks[selected[1]]*M + selected[0]
                assert word % modulus == ordinary % modulus
                assert (right if hit else word) % modulus == (
                    rhs if selected == cols[p] else ordinary) % modulus
                pairs += 1
                replaced += hit
    return len(strings)**2, pairs, replaced, negative


def word_dots():
    count = 0
    for h in range(5):
        M = 2*h+2
        slots = [[2*(p+1)] for p in range(h)]
        slots += [[2*j+1 for j in range(a, h-b+1)]
                  for a, b in product(range(h+1), repeat=2)]
        for (p, accepted), t, W, seed in product(enumerate(slots), range(5), range(1, 10), range(4)):
            m = [1 + (k+seed) % 3 for k in range(M)]
            x = [(-1)**(k+seed)*(k+seed+1) for k in range(M)]
            raw = sum(m[k]*(int(k in accepted) + t*(k+1)**(p+1))*x[k] for k in range(M))
            bank = [v % 2**W for v in x + [-7, 12, -1]]
            acc = 0
            for k in reversed(range(M)):
                z = entry(h, t, k, p) % 2**W
                acc = (acc + (m[k]*z % 2**W)*bank[k]) % 2**W
            assert acc == raw % 2**W
            count += 1
    return count


def shifted_sums():
    """Read the addressed block in bits and compare with direct integer access."""
    count = 0
    for M, r, W in product(range(1, 5), range(5), [1, 2, 7, 12]):
        order = offsets(M, r)
        values = {a: [(-1)**(k+i)*(i+1+k) for k in range(M)] for i, a in enumerate(order)}
        words = [x for a in order for x in values[a]] + [-1, 23]
        bank = [(x >> b) & 1 for x in words for b in range(W)]
        weights = [(k+1)*entry(2, 3, k, r) for k in range(M)]
        for a in order:
            rank = sum(d*(M+1)**j for j, d in enumerate(a))
            skipped = sum(sum(i // (M+1)**j % (M+1) for j in range(r)) <= M
                          for i in range(rank))
            length = skipped*M*W
            front, rest = bank[:length], bank[length:]
            total = 0
            for k in reversed(range(M)):
                x = sum(rest[k*W+b] << b for b in range(W))
                total = (total + weights[k]*x) % 2**W
            assert total == sum(w*x for w, x in zip(weights, values[a])) % 2**W
            assert front+rest == bank and skipped == order.index(a)
            count += 1
    return count


def check_system(h, M, r, t, v):
    # Permit shorter station lists as additional algebraic checks.
    D = [[entry(h, t, k, j) for j in range(r+1)] for k in range(M)]
    assert model["check_generic"]([row[:r] for row in D])
    m = tuple(1 + k % 2 for k in range(M))
    target = tuple(1 + j % 2 for j in range(r))
    z = [row[r] for row in D]
    blocks = offsets(M, r)
    cols = [(k, a) for a in blocks for k in range(M)]
    rows = [(q, a) for a in blocks if sum(a) < M for q in range(M+r)]
    n = len(cols)
    assert n == len(rows) == M*comb(M+r, r)

    def coefficient(mult, offset, level):
        pop = model["sub"](target, offset) + (level,)
        if min(pop) < 0:
            return 0
        return model["reference"](D, pop, mult)

    old = {(k, a): coefficient(model["bump"](m, k), a, v-1) for k, a in cols}
    new = [coefficient(model["bump"](m, k), a, v) for k, a in cols]
    dot = {a: sum(m[k]*z[k]*old[k, a] for k in range(M)) for a in blocks}
    assert all(dot[a] == v*coefficient(m, a, v) for a in blocks)
    A, rhs = [], []
    for q, a in rows:
        row = [0]*n
        if q < M:
            row[cols.index((q, a))] = 1
            for j in range(r):
                row[cols.index((q, model["bump"](a, j)))] = -D[q][j]
            rhs.append(dot[a] + v*z[q]*old[q, a])
        else:
            j = q-M
            for k in range(M):
                row[cols.index((k, model["bump"](a, j)))] = m[k]*D[k][j]
            rhs.append(dot[a]*(target[j]-a[j]))
        assert rhs[-1] == v*sum(c*x for c, x in zip(row, new))
        A.append(row)
    det = model["det"]
    base = det(A)
    assert base != 0
    # Rotate equations and reverse unknowns. Prepend records in descending
    # column, then descending row, and decode the two tables independently.
    rr = list(range(1, n)) + [0]
    cc = list(reversed(range(n)))
    sign = (-1)**(n-1+n*(n-1)//2)
    cells = range(n) if n <= 20 else [0, n//2, n-1]
    for cell in cells:
        ordinary, replaced = [], []
        for p in reversed(cc):
            for q in reversed(rr):
                ordinary.insert(0, A[q][p])
                replaced.insert(0, rhs[q] if p == cell else A[q][p])
        def unpack(table):
            return [[table[i+n*j] for j in range(n)] for i in range(n)]
        assert unpack(ordinary) == [[A[q][p] for p in cc] for q in rr]
        assert det(unpack(replaced)) == new[cell]*v*sign*base
    assert det(unpack(ordinary)) == sign*base

    # Now use the actual two numberings, including the smaller row odometer.
    # Reconstruct entries from the decoded digits, independently of the
    # scatter into A above.
    by_index = [decode(p, M, M, r) for p in range(n)]
    visits = dict((a, i) for i, a in ranked_visits(M, r))
    for row_index in range(n):
        tag, a = decode(row_index, M+r, M-1, r)
        for p, (k, b) in enumerate(by_index):
            diff = [j for j in range(r) if a[j] != b[j]]
            bump = len(diff) == 1 and b[diff[0]] == a[diff[0]] + 1
            if tag < M:
                value = (int(not diff) - (D[k][diff[0]] if bump else 0)) if tag == k else 0
                right = dot[a] + v*z[tag]*old[tag, a]
            else:
                j = tag-M
                value = m[k]*D[k][j] if bump and diff[0] == j else 0
                right = dot[a]*(target[j]-a[j])
            assert value == A[row_index][p] and right == rhs[row_index]
            assert visits[b]*M+k == p
    for cell in cells:
        k, a = cols[cell]
        table = [[rhs[q] if p == visits[a]*M+k else A[q][p]
                  for p in range(n)] for q in range(n)]
        assert det(table) == new[cell]*v*base
    return len(cells)


def positive_frames():
    """Compare every level and final quotient with direct series multiplication."""
    reference, det = model["reference"], model["det"]
    count = 0
    for m, t, p in product(range(1, 5), range(1, 5), range(5)):
        A = [[1, -t], [0, m*t]]
        base = det(A)
        bank = [reference([[t]], (u,), (m+1,)) if u >= 0 else 0 for u in (p, p-1)]
        for v in range(1, 5):
            dot = m*t*bank[0]
            answer, rem = divmod(dot, v)
            assert rem == 0 and answer == reference([[t, t]], (p, v), (m,))
            if (m, t, p) == (2, 2, 1) and v <= 3:
                assert bank == [[6, 1], [48, 6], [240, 24]][v-1]
                assert answer == [24, 96, 320][v-1]
            rhs = [dot + v*t*bank[0], dot*p]
            for j in range(2):
                table = [row.copy() for row in A]
                for i in range(2):
                    table[i][j] = rhs[i]
                bank[j], rem = divmod(det(table), v*base)
                expected = reference([[t, t]], (p-j, v), (m+1,)) if p >= j else 0
                assert rem == 0 and bank[j] == expected
            count += 1
    return count


def recursive_samples():
    """Expected answers of the single-slot calls in HasseCoverChecks, active first."""
    examples = [((), 1), ((-1, 1), 0), ((0, 1), 4), ((2, 0), 12),
                ((1, 1, 1), 192), ((3, 1), 320)]
    for targets, expected in examples:
        pop = targets[::-1]
        D = [[entry(1, 2, 0, p) for p in range(len(pop))]]
        direct = 0 if any(x < 0 for x in pop) else model["reference"](D, pop, (2,))
        assert model["comom"](D, pop, (2,)) == direct == expected
    return len(examples)


def mask_samples():
    """Check full minors before dropping trailing zero coordinates for recursion."""
    examples = [
        (0, (0,), [(1, 1)], []),
        (0, (2,), [(1, 13), (2, 39), (3, 79)], []),
        (0, (3,), [(1, 40), (2, 203), (3, 580), (4, 1261)], []),
        (2, (1, 1) + (0,)*9, [(2, 9661), (3, 21547), (4, 38137)], [(0, 1)]),
    ]
    for h, pop, expected, edges in examples:
        assert len(pop) == h + (h+1)**2
        copies = (1,)*(2*h+2)
        points = []
        for t in range(1, expected[-1][0]+1):
            D = [[entry(h, t, k, p) for p in range(len(pop))] for k in range(len(copies))]
            if model["check_generic"](D):
                # The recurrence removes zero coordinates before assembling a system.
                value = model["comom"](D, pop, copies)
                assert value == model["reference"](D, pop, copies)
                points.append((t, value))
        assert points == expected and len(points) == sum(pop)+1
        coefficient = model["interp0"](points)
        # Independently form the unreduced signed pair that reaches the
        # 24-bit divider in the small Lean simulations.
        num, den = 0, 1
        for t, value in points:
            top = value * prod(x for x, _ in points if x != t)
            bottom = prod(x-t for x, _ in points if x != t)
            num, den = num*bottom + top*den, den*bottom
            assert max(abs(num), abs(den)) < 2**23
        assert den and divmod(num, den) == (coefficient, 0) and coefficient == 1
        count = coefficient * prod(map(factorial, pop))
        assert count == model["brute"](model["closed"](sum(pop), edges))
    return len(examples)


@lru_cache(None)
def proper_matrix(t):
    # A proper nonempty matching through four labels consists of one
    # edge. The inactive ten columns contain every restricted test.
    D = [[entry(2, t, i, p) for p in range(11)] for i in range(6)]
    if t:
        assert model["check_generic"]([row[:-1] for row in D])
    return D


@lru_cache(None)
def proper_answer(pop):
    """Use the actual census from the first grid call. There is one core order."""
    assert len(pop) == 11 and pop[:2] == (1, 1)
    def point(t):
        return model["reference"](proper_matrix(t), pop, (1,)*6)
    # A passing subset of size n+1 suffices for the degree-n polynomial.
    points = [(t, point(t)) for t in range(2, sum(pop)+3)]
    coeff = model["interp0"](points)
    assert coeff == point(0)
    return coeff * prod(map(factorial, pop))


def core_dispatch():
    """Enumerate all labelled strict orders through five labels, in either orientation."""
    from check_interpolation import check_wiring, proper_replay
    import check_segments
    check_wiring()
    flow = run_path(str(Path(__file__).with_name("check_flow.py")))
    body, original = flow["program"]("adaptiveBody"), flow["program"]("pairedBody")
    costs = run_path(str(Path(__file__).with_name("check-time-bounds.py")))
    defs = costs["definitions"]()
    paths = Counter()
    visits = Counter()
    counts = []
    for n in range(6):
        # At n=5 check the matching, tuple indices, fibres and subset recurrence.
        # At proper cores fullBudget is a simulation cutoff for reaching
        # the first grid call. It is not a time claim for this branch.
        budgets = {mode: costs["evaluate"](defs, mode, costs["polynomial"](n))[""]
                   for mode in ("emptyBudget", "fullBudget")}
        pairs = list(combinations(range(n), 2))
        count = 0
        for choices in product(range(3), repeat=len(pairs)):
            pred = [0]*n
            for (i, j), direction in zip(pairs, choices):
                if direction == 1:
                    pred[j] |= 1 << i
                elif direction == 2:
                    pred[i] |= 1 << j
            if any(pred[j] >> i & 1 and pred[i] & ~pred[j] for i, j in product(range(n), repeat=2)):
                continue
            # The input labels need not be a topological ordering.
            edges = [(i, j) for i, j in product(range(n), repeat=2) if pred[j] >> i & 1
                     and not any(pred[j] >> v & 1 and pred[v] >> i & 1 for v in range(n))]
            core = set()
            for i, j in reversed(edges):
                if i not in core and j not in core:
                    core.update((i, j))
            assert all(i in core or j in core for i, j in edges)
            rel = {(i, j) for i, j in product(range(n), repeat=2) if pred[j] >> i & 1}
            q = check_segments.check_visits(n, sorted(core), rel)
            visits[q] += 1
            extensions = model["brute"](pred)
            assert 1 <= q <= extensions
            assert 0 < extensions <= factorial(n)
            assert bool(core) == any(pred) == (extensions < factorial(n))
            if len(core) == n:
                assert sum(all(not (pred[j] >> i & 1) for a, j in enumerate(order)
                               for i in order[a+1:]) for order in permutations(core)) == extensions
            if n <= 4:
                fuel = budgets["fullBudget" if core else "emptyBudget"]
                branch, pop = flow["check_order"](body, original, pred, core, extensions, fuel)
                paths[branch] += 1
                if branch == "proper":
                    assert len(core) == 2 and proper_answer(pop) == extensions
                    proper_replay(body, original, pred, extensions, pop)
                    answer, _, cuts = check_segments.compare(n, rel)
                    assert answer == extensions and len(cuts) == 1
            count += 1
        counts.append(count)
    assert counts == [1, 1, 3, 19, 219, 4231]
    assert paths == {"empty": 5, "full": 102, "proper": 136}
    print(dict(sorted(visits.items())), "compatible order counts and frequencies through five labels")
    print(sum(q * cases for q, cases in visits.items()),
          "subtotals and fibre sizes checked by sparse convolution and literal enumeration")
    print(dict(paths), "Python paths through four labels,",
          proper_answer.cache_info().currsize, "proper-core censuses, both controllers halted with algebraic interpolation")
    return sum(counts)


def full_empty_grids():
    """Compare the shortcut with all n+49 samples of the original empty-core grid."""
    samples = 0
    for n in range(13):
        points = []
        for t in range(1, n+50):
            D = [[entry(0, t, i, 0)] for i in range(2)]
            assert D == [[t], [1+2*t]] and model["check_generic"](D)
            value = model["comom"](D, (n,), (1, 1))
            assert value == model["reference"](D, (n,), (1, 1))
            assert value == sum(t**i * (1+2*t)**(n-i) for i in range(n+1))
            points.append((t, value))
        coefficient = model["interp0"](points)
        assert coefficient == 1 and coefficient * factorial(n) == model["brute"]([0]*n)
        samples += len(points)
    return samples


def degree_bounds():
    """Integer rounding at the label-to-input conversion, including n = 0."""
    count = 0
    for n, d in product([*range(257), 1023, 1024, 10**6], range(65)):
        length = n+1+n*n
        e = max(4, (d+2)//2)
        assert max(8, d+1) <= 2*e
        assert (n+1)**max(8, d+1) <= 2**e*(length+1)**e
        assert (n+1)**(2*d+1) <= (length+1)**max(1, 2*d)
        assert (n+1)**8 <= 4*length**4
        assert (n+1)**8 <= 2*(length+1)**4
        assert (length+1)**4 <= 2**4*(n+1)**8
        assert e == 4 if d <= 7 else e > 4
        count += 1
    return count


def cost_bounds():
    count = 0
    for T, w in product(range(40), range(50)):
        W = w+1
        mul = 4*(W+1) + W*(2*W+3)+1
        entry_cap = (2**11*(T+2)**2*(T+1)**3 + 2**8*(T+1)**4)*(W+1)**2 + 15*W+15+mul
        mult = 2*(T*(2*T+4)+T+2)+2*T+3 + T*(9*W+10)+T+7*w+16 + T+1
        read = 2*T+2 + T*(2*W+3)+1 + 3*(W+1) + (T+1)*W+1
        step = entry_cap + mult + read + 2*(6*W+6+mul) + 10*W+10
        assert 5*W+4 + T*(step+1)+T+2 <= 2**14*(T+2)**6*(W+1)**2
        cleanup = 2*(T*T*W+1)+T+1
        level = 1+W*(9*W+10)+W+7*w+16+1
        assert cleanup+level+10*W+10+mul <= 2**14*(T+1)**2*(W+1)**2
        cap = 2**14*(T+2)**6*(W+1)**2
        branch = 3*T+3 + 3*T+2 + 1
        copy = 2*(6*T+3)
        compare = 3*(2*T+1)
        shifted = copy+2*T+2 + 2*(T*(2*T+4)+T+2)+T+2 + compare
        trial = shifted+W+1+entry_cap+6*W+6+1
        scan = 3*w+7 + T*(trial+1)+T+2
        ce = 3*T+3 + T+1 + copy+compare+scan+1 + 1
        prod = 6*W+6+mul
        weight = entry_cap+mult+prod+2*W+2
        pc = 4*(T+1)+shifted+weight+3*w+7+1
        assert branch+4*(T+1)+ce+pc+2*(2*T+1)+2*W+2 <= cap
        diff = mult+read+1+3*T+2 + 8*W+8+2*T+1+T+1
        assert 2*(2*W+2)+branch+4*(T+1)+entry_cap+level+3*prod+8*W+8+diff <= cap
        L = (T+1)**T
        digit = T*(2*(T+1)+6)+4
        rank = digit+L*(digit+6*T*T+2*T+6+3)+1+T*T+T+1
        def extra(width):
            addr = L*T+T
            return (2*T+2+4*T+2+rank+L*(2*T+3)+L+2 +
                    addr*(2*width+3)+1+3*(width+1)+(addr+1)*width+1+L+1)
        assert extra(W) <= extra(1)*(W+1)**2
        count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions for the finite checks")
    for M, r in product(range(6), range(6)):
        offsets(M, r)
    cases = [(0, 2, 0), (1, 4, 0), (1, 4, 1), (1, 2, 2), (1, 3, 2)]
    counts = [check_system(h, M, r, t, v) for h, M, r in cases
              for t, v in product([2, 5], [1, 2, 3])]
    counts.append(check_system(1, 4, 2, 2, 1))
    print("36 offset domains,", word_dots(), "word sums,", shifted_sums(), "shifted sums,",
          len(counts), "systems,",
          sum(counts), "Cramer cells in each of two orders,", cost_bounds(), "cost pairs")
    addresses, comparisons, hits = index_checks()
    print(addresses, "decoded addresses,", comparisons, "column tests,", hits, "matches,",
          pair_words(), "word pairs")
    strings, pairs, replaced, negative = paired_arithmetic()
    print(strings, "bit comparisons,", pairs, "paired entries,", replaced, "replacements,",
          negative, "negative population differences")
    print(positive_frames(), "positive frame quotients and successor banks")
    print(recursive_samples(), "recursive calls,", mask_samples(), "masks through interpolation,",
          degree_bounds(), "degree conversions")
    print(core_dispatch(), "labelled posets,", full_empty_grids(),
          "samples across 13 full empty-core grids")
