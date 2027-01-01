"""Run with python3 -B. Read raw lists, then pack and query both tries.

The raw image, trie bank and serial root table have independent dirty
contents. Routing and the sorted lists are logical. In the signed case
reopen the root table for every prime, then run the existing caller.
"""
from collections import Counter
from itertools import product
from random import Random
from unittest.mock import patch

import check_cut_bank_delivery as delivery
from check_bias_readback import adc
from check_cut_head_bank import Bank
from check_cut_panel_words import fetch, put, route
from check_cut_pivot import depth, rank


def restore(raw, rng, stats):
    """Stage in vertex order. Only n, e and the bit image drive the reader."""
    n, e = len(raw), sum(map(len, raw))
    size = (n+e)*n.bit_length()
    image = Bank(n, size, rng)
    guard = [rng.randrange(2) for _ in range(9)]
    image.bits.extend(guard)
    _, end = image.stage(0, raw)
    assert end == size and image.bits[size:] == guard
    assert image.cost == (n+e)*image.stamp
    before = image.bits[:]
    rows, cursor, control = [], 0, 0
    for _ in range(n):
        control += 1
        row = []
        for _ in range(e+1):
            key, cursor = image.transfer(cursor)
            control += 1
            if key is None:
                break
            row.append(key)
        else:
            raise AssertionError('Missing row terminator')
        rows.append(row)
    assert cursor == size and rows == raw and image.bits == before
    assert image.cost+control == (n+e)*(image.stamp+image.read+1)+n
    stats.update(raw_words=n+e, raw_charge=image.cost+control)
    return rows


def graft(directory, h, mask):
    if directory is None:
        return None
    if not h:
        return True if mask else directory[1]
    # Keep a fork even if neither child has any hits.
    return tuple(graft(t, h-1, mask) for t in directory)


class Index:
    def __init__(self, allowance, slots, rng):
        count = max(allowance, slots)
        self.A = 2*((1+3*count).bit_length()+1)
        self.stride = 2*self.A+1
        self.end = 1+count*self.stride
        self.limit = slots*self.A
        assert max(self.end, self.limit) < 1 << self.A
        self.data = bytearray(z & 1 for z in rng.randbytes(self.end+7))
        self.roots = bytearray(z & 1 for z in rng.randbytes(self.limit+7))
        self.next, self.cost = 1, 0
        self.entries = []
        self.audited = None

    def add(self, x, y):
        z, fee = adc(self.A, x, y)
        self.cost += fee
        assert z == x+y < 1 << self.A
        return z

    def word(self, pos, w, value=None, *, slot=False):
        if slot:
            assert 0 <= pos and pos+w <= self.limit
            data = self.roots
        else:
            assert 0 < pos and pos+w <= self.end
            data = self.data
        if value is not None:
            assert 0 <= value < 1 << w
        out = 0
        for i in range(w):
            if value is None:
                out |= data[pos+i] << i
            else:
                data[pos+i] = value >> i & 1
            self.cost += 2*self.A+1
        return out

    def transfer(self, pos, value=None):
        start = self.cost
        x = self.word(pos, self.A, value, slot=True)
        end = self.add(pos, self.A)
        assert self.cost-start == self.A*(self.stride+1)
        return x, end

    def save(self, t):
        if t is None:
            return 0
        left, right = (0, 0) if t is True else (self.save(t[0]), self.save(t[1]))
        root = self.next
        assert max(left, right) < root
        for w, value in ((self.A, left), (self.A, right), (1, int(t is True))):
            self.word(self.next, w, value)
            self.next = self.add(self.next, w)
        assert self.next == root+self.stride
        return root

    def read(self, ptr, k, d):
        for i in range(d+1):
            carry, fee = adc(self.A, ptr, (1 << self.A)-1)
            self.cost += fee+1
            if carry >> self.A:
                if i == d:
                    return bool(self.word(self.add(ptr, 2*self.A), 1))
                self.cost += 1
                at = self.add(ptr, self.A if k & 1 else 0)
                ptr = self.word(at, self.A)
            k //= 2
        return False

    def check(self, t, root, k, d, expected):
        """Derive the price independently using only the logical path."""
        start, a = self.cost, self.A
        actual = self.read(root, k, d)
        assert actual == expected
        steps = 0
        for j in range(d):
            if t is None:
                break
            steps += 1
            t = t[k >> j & 1]
        assert (t is True) == expected
        paid = (d+1)*(a+1)+steps*(a+1+a*self.stride)
        node = a+1+max(1+a*self.stride+a, self.stride+a)
        assert self.cost-start == paid+int(t is not None)*(a+self.stride) <= (d+1)*node
        return actual

    def audit(self, t, ptr, next_bit, stats):
        """Follow absolute pointers after every panel has been saved."""
        if t is None:
            assert ptr == 0
            return next_bit
        a = self.A
        assert 1 <= ptr and ptr+self.stride <= self.next
        left, right = [sum(self.data[base+i] << i for i in range(a))
                       for base in (ptr, ptr+a)]
        assert self.data[ptr+2*a] == int(t is True)
        if t is True:
            assert left == right == 0
        else:
            stats['empty_forks'] += left == right == 0
            next_bit = self.audit(t[0], left, next_bit, stats)
            next_bit = self.audit(t[1], right, next_bit, stats)
        assert ptr == next_bit
        return ptr+self.stride


def prepare(raw, panels, allowance, slots, rng, stats):
    n = len(raw)
    h = depth(n)
    index = Index(allowance, slots, rng)
    before, prior = index.data[:], index.roots[:]
    addresses = []
    for (s, t), directory in panels.items():
        start = index.next
        mask, pairs = (graft(directory, h, flag) for flag in (True, False))
        addresses.extend((index.save(mask), index.save(pairs)))
        index.entries.append(((s, t), mask, pairs))
        cost = len(t)*(3*(h+1)+1)
        for x in s:
            row = set(raw[x])
            cost += len(row)*(2*(h+1)+1)+len(row.intersection(t))*(h+1)+h+2
        assert index.next-start <= 2*cost*index.stride
    assert index.data[0] == before[0] and index.data[index.next:] == before[index.next:]
    pos, writes = 0, index.cost
    for address in addresses:
        _, pos = index.transfer(pos, address)
    a, root_cost = index.A, index.cost-writes
    assert index.roots[pos:] == prior[pos:] and pos == 2*len(panels)*index.A
    nodes, rem = divmod(index.next-1, index.stride)
    assert not rem and nodes <= allowance
    assert writes == nodes*(2*(a*(2*a+1)+a)+2*a+1+a)
    stats.update(panels=len(panels), nodes=nodes, write_charge=writes, root_write=root_cost)
    index.image = bytes(index.data), bytes(index.roots)
    return index


def reopen(index, stats):
    start, cursor, pos = index.cost, 1, 0
    opened, checks = {}, Counter()
    for key, mask, pairs in index.entries:
        source, pos = index.transfer(pos)
        entry, pos = index.transfer(pos)
        cursor = index.audit(mask, source, cursor, checks)
        cursor = index.audit(pairs, entry, cursor, checks)
        opened[key] = mask, source, pairs, entry
    assert cursor == index.next and pos == 2*len(opened)*index.A
    if index.audited is None:
        stats.update(checks)
        index.audited = checks
    assert checks == index.audited
    stats.update(root_read=index.cost-start, roots=2*len(opened))
    return opened


def verify(raw, panels, allowance, slots, rng, stats):
    n, h = len(raw), depth(len(raw))
    index = prepare(raw, panels, allowance, slots, rng, stats)
    roots = reopen(index, stats)
    start = index.cost
    for (s, t), (mask, source, pairs, entry) in roots.items():
        for x in range(n):
            index.check(mask, source, x, h, x in s)
            stats.update(masks=1, present_empty=x in s and not set(t).intersection(raw[x]))
            for y in range(n):
                expected = x in s and y in t and y in raw[x]
                index.check(pairs, entry, x+(y << h), 2*h, expected)
                stats.update(pairs=1, hits=expected)
    assert index.image == (index.data, index.roots)
    stats.update(read_charge=index.cost-start)


def rectangles(rng, stats):
    # Each dimension varies independently, including empty or unbalanced cuts.
    for m, w in product(range(4), repeat=2):
        n = m+w
        h = depth(n)
        for bits in range(1 << (m*w)):
            ids = rng.sample(range(n), n)
            s, t = tuple(ids[:m]), tuple(ids[m:])
            raw = [[] for _ in ids]
            directory = None
            for i, x in enumerate(s):
                raw[x] = [y for j, y in enumerate(t) if bits >> (w*i+j) & 1]
                seen = None
                for y in raw[x]:
                    seen = put(seen, y, h, True)
                directory = put(directory, x, h, (raw[x], seen))
            # A standalone rectangle can have nonempty shores at depth zero.
            # Use the panel bound for its node allowance.
            e = bits.bit_count()
            cost = (w+e)*(3*(h+1)+1)+m*(h+2)
            verify(raw, {(s, t): directory}, 2*cost, 2, rng, stats)
            stats['rectangles'] += 1


def hosts(rng, stats):
    for n, density in product((0, 1, 2, 3, 5, 8, 11), (0, 30, 70, 100)):
        raw = [[y for y in range(n) if x != y and rng.randrange(100) < density]
               for x in range(n)]
        for row in raw:
            row.extend(row[::2])
            rng.shuffle(row)
        rows = restore(raw, rng, stats)
        for order in (list(range(n)), rng.sample(range(n), n)):
            charges = Counter()
            panels = route(rows, order, charges)
            assert len(panels) == 2*((1 << depth(n))-1)
            covered = [(x, y) for s, t in panels for x in s for y in t]
            assert sorted(covered) == [(x, y) for x in range(n) for y in range(n) if x != y]
            verify(raw, panels, 2*charges['route_limit'], 8*n, rng, stats)
            stats.update(orders=1, reordered=order != sorted(order))
        stats.update(hosts=1, repeated=any(len(set(r)) < len(r) for r in rows))


def signed(rng, stats):
    """Keep the supplier's sorted support lists. Replace its bit probes."""
    pad, build = delivery.padded, delivery.build
    index = None

    def restored(raw, *args):
        return pad(restore(raw, rng, stats), *args)

    def save(raw, order, charges):
        nonlocal index
        assert index is None
        tables = route(raw, order, charges)
        index = prepare(raw, tables, 2*charges['route_limit'], 8*len(raw), rng, stats)
        return tables

    class Row:
        def __init__(self, panel, x, h):
            self.directory, self.roots = panel
            self.x, self.h = x, h

        def __getitem__(self, field):
            if field == 1:
                return self
            assert field == 0
            row = fetch(self.directory, self.x, self.h)
            stats['opens'] += 1
            assert row is not None
            return row[0]

        def member(self, y):
            _, _, pairs, entry = self.roots
            row = fetch(self.directory, self.x, self.h)
            expected = fetch(row[1], y, self.h) is not None
            key = self.x+(y << self.h)
            actual = index.check(pairs, entry, key, 2*self.h, expected)
            stats.update(pairs=1, hits=actual)
            return True if actual else None

    def lookup(obj, x, h):
        return obj.member(x) if isinstance(obj, Row) else Row(obj, x, h)

    def linked(ext, seq, p, tables, banks, tensor, counts):
        roots = reopen(index, stats)
        current = {key: (tables[key], addresses) for key, addresses in roots.items()}
        # In this power-of-two fixture every shore occurs once as a source.
        masks = {frozenset(s): pair[:2] for (s, t), pair in roots.items()}
        assert len(masks) == len(roots)
        h = depth(len(seq))

        class Filter(set):
            def __and__(self, shore):
                # The compiler builds both orientations and the shores with
                # its own set constructor. The field oracle uses plain sets.
                if not isinstance(shore, Filter):
                    return super().__and__(shore)
                mask, source = masks[frozenset(shore)]
                start = index.cost
                result = {x for x in self if index.check(mask, source, x, h, x in shore)}
                stats.update(masks=len(self), kept=len(result), mask_charge=index.cost-start)
                return result

        indegree = {y: sum(y in row for row in ext) for y in seq}
        expected = 0
        for s, t in roots:
            width = rank([ext[x] for x in s], t, banks.word.q)
            volume = sum(len(set(ext[x])) for x in s)+sum(indegree[y] for y in s+t)
            expected += p*width*volume
        previous = stats['masks']
        start = index.cost
        with patch.object(delivery.net, 'set', Filter, create=True):
            program = build(ext, seq, p, current, banks, tensor, counts)
        stats.update(rounds=1, read_charge=index.cost-start)
        assert stats['masks']-previous == expected
        assert stats['opens'] == counts['opens'] and stats['pairs'] == counts['probes']
        assert stats['root_read'] == stats['rounds']*stats['root_write']
        assert index.image == (index.data, index.roots)
        return program

    with patch.object(delivery, 'padded', restored), patch.object(delivery, 'route', save), \
            patch.object(delivery, 'fetch', lookup), patch.object(delivery, 'build', linked):
        delivery.main()
    assert stats['rounds'] == 17
    stats.update(width=index.A, tree_bits=index.end, root_bits=index.limit)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng, stats = Random(182503), Counter()
    rectangles(rng, stats)
    assert stats['rectangles'] == 689
    print('Rectangles', ' '.join(f'{k}={stats[k]}' for k in sorted(stats)))
    stats.clear()
    hosts(rng, stats)
    assert stats['repeated'] and stats['reordered'] and stats['empty_forks']
    print('Routed hosts', ' '.join(f'{k}={stats[k]}' for k in sorted(stats)))
    stats.clear()
    signed(rng, stats)
    print('Signed lookup', ' '.join(f'{k}={stats[k]}' for k in sorted(stats)))
