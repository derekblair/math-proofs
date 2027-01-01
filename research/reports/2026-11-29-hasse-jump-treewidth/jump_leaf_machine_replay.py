"""Check factored rule compilation independently of the guide searches.

Compare a structural rule test using bitsets and full target trees with a
list implementation using only indexed subtree records, priced bags, and
a sparse transition dictionary. Check every proposed root and first tree.
"""

from collections import Counter
from itertools import product


def names(mask):
    return tuple(i for i in range(mask.bit_length()) if mask >> i & 1)


def parts(t):
    return (t,) + tuple(p for child in t[2:] for p in parts(child))


dummy = (0, 0)


def follows(p, x, y):
    if x is None and y is None:
        return p is None or len(p) == 2
    if p is None or len(p) == 2:
        return False
    if x is not None and y is not None:
        return p[2:] == (x, y)
    z = x if y is None else y
    return z == p or p[2:] == (z, dummy)


def encode(slots, p):
    if p is None:
        return (0, 0, (), False, 0, 0, False)
    index = slots.index(p)
    prefix = index, p[1], names(p[0])
    if len(p) == 2:
        return prefix + (False, 0, 0, False)
    return prefix + (True, slots.index(p[2]), slots.index(p[3]), p[3] == dummy)


def advance(p, x, y):
    a, b = x[0], y[0]
    if not p[3]:
        return not (a or b)
    if a and b:
        return (a, b) == p[4:6]
    return bool((a or b) and ((a or b) == p[0] or (p[6] and (a or b) == p[4])))


def targets():
    tips = (dummy, (1, 0), (0, 1), (2, 1))
    forks = tuple((0, 0, a, b) for a, b in product(tips, repeat=2))
    return tips + forks + tuple((1, 1, a, b) for a, b in product(forks, repeat=2))


def compare_slots(stats):
    for t in targets():
        slots = (None,) + parts(t)
        for p, x, y in product(slots, repeat=3):
            direct = follows(p, x, y)
            assert advance(*(encode(slots, z) for z in (p, x, y))) == direct
            stats["incoming triples"] += 1
            stats["legal triples"] += direct


def shorten(letters):
    w = list(letters)
    while True:
        for i in range(len(w)):
            for j in range(i + 1, len(w)):
                lo, hi = sorted((w[i], w[j]))
                if i + 1 == j and lo != hi:
                    continue
                if all(lo <= x <= hi for x in w[i:j+1]):
                    del w[i+1:max(i+2, j)]
                    break
            else:
                continue
            break
        else:
            return tuple(w)


def expand(h):
    mask, letter, *tail = h
    if not tail:
        return h
    left, right = tail
    for i in reversed(letter):
        left, right = (mask, i, left, right), dummy
    return left


def send(mask, load, x, y):
    if x is None and y is None:
        return mask, load
    if x is not None and y is not None:
        return mask, (load,), expand(x), expand(y)
    u = x if y is None else y
    if len(u) == 4 and u[0] == mask:
        return mask, shorten((load,) + u[1]), u[2], u[3]
    return mask, (load,), expand(u), dummy


def compress(word, a, free):
    gap = max(0, free - 2*a - 1)
    ranks = tuple(x if x <= a else max(0, x-gap) for x in word)
    for _ in word:
        pairs = ((i, j) for i in range(len(ranks)) for j in range(i+1, len(ranks)))
        for i, j in pairs:
            if j == i+1 and ranks[i] != ranks[j]:
                continue
            segment = ranks[i:j+1]
            if {min(segment), max(segment)} == {ranks[i], ranks[j]}:
                ranks = ranks[:i+1] + ranks[max(i+2, j):]
                break
        else:
            break
    return tuple(x if x <= a else x+gap for x in ranks)


def dictionary(heads, cap, price):
    targets = [dummy]
    for h in heads:
        targets.append(expand(h))
        targets.extend(h[2:])

    def header(h):
        form = ((True, h[1], targets.index(h[2]), targets.index(h[3])) if len(h) == 4
                else (False, (h[1],), 0, 0))
        return names(h[0]), targets.index(expand(h)), form, price(h[0])

    def produce(mask, a, free, i, x, y):
        if x and y:
            return True, (i,), x[1], y[1]
        if not x and not y:
            return False, (i,), 0, 0
        other, target, (fork, word, left, right), _ = x or y
        if fork and mask == other:
            return True, compress((i,) + word, a, free), left, right
        return True, (i,), target, 0

    headers = tuple(map(header, heads))
    options = (None,) + headers
    result = set()
    for k, (mask, _, form, a) in enumerate(headers, 1):
        r = max(0, cap - len(mask))
        for i in range(r+1):
            if i > a and i < r-a:
                continue
            for x, y in product(range(len(options)), repeat=2):
                if produce(mask, a, r, i, options[x], options[y]) == form:
                    result.add((k, i, x, y))
    return result


def compare_output(stats):
    cap = 5
    price = lambda mask: (mask + 1) % 3
    tips = tuple(product((0, 1), (0, 1)))
    forks = tuple((0, w, x, dummy) for w in ((0,), (1,), (0, 1)) for x in tips)
    heads = tips + forks + ((0, (1,), tips[2], tips[3]),)
    options = (None,) + heads
    table = dictionary(heads, cap, price)
    for k, h in enumerate(heads, 1):
        a, r = price(h[0]), cap - h[0].bit_count()
        for raw, x, y in product(range(r+1), range(len(options)), range(len(options))):
            value = min(i for i in range(raw, r+1) if i <= a or i >= r-a)
            rounded = raw if raw <= a else max(raw, r-a)
            assert ((k, rounded, x, y) in table) == (send(h[0], value, options[x], options[y]) == h)
            stats["output trials"] += 1
            stats["rounded up"] += raw != rounded


def first_trees(pool, test):
    old = {}
    while True:
        fresh = {}
        eligible = tuple(x for x in pool if x in old)
        for v in pool:
            if v in old:
                continue
            for arity in range(3):
                for children in product(eligible, repeat=arity):
                    if test(v, children):
                        fresh[v] = (v, tuple(old[x] for x in children))
                        break
                if v in fresh:
                    break
        if not fresh:
            return old
        old.update(fresh)


def local(stats, edge, cap, target):
    # One incoming port, outgoing boundary {0}. The second input is
    # fixed to a terminal at the root and absent everywhere below it.
    interface = 1
    slots = (None,) + parts(target)
    second = (None, dummy)
    heads = ((0, 0), (0, 1), (1, 0), (1, 1),
             (0, (0,), (1, 0), dummy), (0, (1,), (1, 0), dummy))
    price = lambda m: m
    switches = dictionary(heads, cap, price)
    edges = ((0, 1), (1, 0)) if edge else ()
    masks = range(4)

    def direct(row, children):
        b, seen, p, q, out = row
        union, branches, ports = b, [], []
        for bag, below, pin, other, h in children:
            if not below & ~b or below & b & ~bag or below & union & ~b:
                return False
            if edge and below != 3:
                return False
            if bool(below & interface & ~b) != (pin is not None) or other is not None:
                return False
            if pin:
                branches.append(h)
            union |= below
            ports.append(pin)
        if union != seen or not follows(p, *(ports + [None]*(2-len(ports)))):
            return False
        if p and p[0] != b & interface:
            return False
        m = b & interface
        raw = (b & ~interface).bit_count() + (p[1] if p else 0)
        r, a = cap - m.bit_count(), price(m)
        load = min(i for i in range(raw, r+1) if i <= a or i >= r-a)
        return out == send(m, load, *(branches + [None]*(2-len(branches))))

    def code(row):
        b, seen, p, q, h = row
        return ((names(b), price(b & interface)), names(seen), encode(slots, p),
                encode(second, q), (heads.index(h)+1, names(h[0])))

    def coded(row, children):
        (bag, a), seen, pin, other, (z, face) = row
        b = set(bag)
        if set(seen) != b.union(*(x[1] for x in children)):
            return False
        if len(children) == 2 and set(children[0][1]).intersection(children[1][1]) - b:
            return False
        tags = [0, 0]
        for j, ((d, _), v, l, r, h) in enumerate(children):
            if not set(v) - b or not b.intersection(v).issubset(d):
                return False
            if any(x in v and x not in b and y not in v for x, y in edges):
                return False
            active = 0 in v and 0 not in b
            if active != bool(l[0]) or r[0]:
                return False
            if active:
                tags[j] = h[0]
        if pin[0] and set(pin[2]) != b.intersection([0]):
            return False
        off = encode(slots, None)
        if not advance(pin, *([x[2] for x in children] + [off]*(2-len(children)))):
            return False
        raw = len(bag) - len(face) + pin[1] + other[1]
        i = raw if raw <= a else max(raw, cap-len(face)-a)
        return (z, i, *tags) in switches

    pool = [(b, v, p, q, h) for b, v, p, q, h in product(masks, masks, slots, second, heads)
            if not b & ~v and b.bit_count() + (p[1] if p else 0) <= cap and h[0] == b & interface]
    coded_pool = [row for row in product(((names(m), price(m & interface)) for m in masks),
                                         map(names, masks), (encode(slots, p) for p in slots),
                                         (encode(second, q) for q in second),
                                         ((i+1, names(h[0])) for i, h in enumerate(heads)))
                  if set(row[0][0]).issubset(row[1]) and len(row[0][0]) + row[2][1] + row[3][1] <= cap
                  and set(row[4][1]) == set(row[0][0]).intersection([0])]
    assert list(map(code, pool)) == coded_pool

    def translate(tree):
        row, kids = tree
        return code(row), tuple(map(translate, kids))

    lhs = first_trees(pool, direct)
    rhs = first_trees(coded_pool, coded)
    assert {code(v): translate(tree) for v, tree in lhs.items()} == rhs
    roots = [v for v in pool if v in lhs and v[1:4] == (3, target, dummy)]
    assert list(map(code, roots)) == [v for v in coded_pool if v in rhs and
                                       v[1] == (0, 1) and v[2][0] == v[3][0] == 1]
    stats["local lists"] += 1
    stats["candidate rows"] += len(pool)
    stats["first trees"] += len(lhs)
    stats["root records"] += len(roots)
    stats["empty answers"] += not roots


if __name__ == "__main__":
    counts = Counter()
    compare_slots(counts)
    compare_output(counts)
    for edge, cap, target in product((False, True), (1, 2), (dummy, (1, 0), (0, 0, (1, 0), dummy))):
        local(counts, edge, cap, target)
    assert counts["root records"] and counts["empty answers"]
    print(dict(counts))
