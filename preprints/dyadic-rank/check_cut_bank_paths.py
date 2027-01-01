"""Run with python3 -B. Build immutable paths and linked keys in one bit bank.

Reuse the dirty banks, rectangle and host fixtures and signed caller.
One scratch bank holds the insertion stack across all path updates.
Only the bit images and the panel order drive queries. Python prepares
the ordered input rows, visits cuts and retains a separate test oracle.
Charges count the specified transfers, adders, tests and branches only.
"""
from collections import Counter
from random import Random
from unittest.mock import patch

import check_cut_bank_delivery as delivery
import check_cut_bank_index as fixture
from check_bias_readback import adc
from check_cut_panel_words import route
from check_cut_pivot import depth, rank


class Stack(fixture.Index):
    """Use the heap's absolute address width and a separate dirty bit stream."""
    rng = Random(182516)

    def __init__(self, A, h):
        self.A, self.stride = A, 2*A+1
        self.end = 1+h*self.stride
        assert self.end < 1 << A
        self.data = bytearray(z & 1 for z in self.rng.randbytes(self.end+11))
        self.guard = self.data[0], self.data[self.end:]
        self.top, self.next, self.cost = 0, 1, 0

    def push(self, sibling, side):
        base = self.next
        assert self.top < base and base+self.stride <= self.end
        for width, value in ((self.A, self.top), (self.A, sibling), (1, side)):
            self.word(self.next, width, value)
            self.next = self.add(self.next, width)
        self.top = base

    def pop(self):
        assert self.top > 0 and self.next == self.top+self.stride
        prev = self.word(self.add(self.top, 0), self.A)
        sibling = self.word(self.add(self.top, self.A), self.A)
        side = self.word(self.add(self.top, 2*self.A), 1)
        assert prev < self.top
        self.top, self.next = prev, self.top
        self.cost += 1
        return sibling, side


class Paths(fixture.Index):
    def __init__(self, n, allowance, slots, rng):
        super().__init__(allowance, slots, rng)
        self.n, self.h = n, depth(n)
        self.stack = Stack(self.A, self.h)
        self.bound = allowance
        self.old = self.data[:], self.roots[:]
        self.cells, self.versions, self.lists = {}, [], []
        self.log = Counter()
        self.fee = self.A*(self.stride+1)
        self.build = 2*self.fee+self.stride+self.A
        self.step = self.A+1+max(1+self.fee, self.A+self.stride)
        self.parent = 2*self.A+5
        self.rate = 2*self.step+self.build+self.parent

    def cell(self, x, y, tag):
        ptr, start = self.next, self.cost
        assert len(self.cells) < self.bound and ptr == 1+len(self.cells)*self.stride
        for width, value in ((self.A, x), (self.A, y), (1, tag)):
            self.word(self.next, width, value)
            self.next = self.add(self.next, width)
        assert self.next == ptr+self.stride and self.cost-start == self.build
        self.cells[ptr] = x, y, tag
        return ptr

    def nonzero(self, ptr):
        carry, fee = adc(self.A, ptr, (1 << self.A)-1)
        self.cost += fee+1
        return bool(carry >> self.A)

    def field(self, ptr, side):
        return self.word(self.add(ptr, side*self.A), self.A)

    def follow(self, ptr, side):
        if not self.nonzero(ptr):
            return 0
        self.cost += 1
        return self.field(ptr, side)

    def insert(self, root, key, x, y):
        """Read the old children on descent, append parents on return."""
        start, cursor, ptr = self.cost, self.next, root
        stack, before = self.stack, self.stack.cost
        assert (stack.top, stack.next) == (0, 1)
        for i in range(self.h):
            side = key >> i & 1
            children = self.follow(ptr, 0), self.follow(ptr, 1)
            stack.push(children[1-side], side)
            ptr = children[side]
        assert stack.next == stack.end
        ptr = self.cell(x, y, 1)
        for _ in range(self.h):
            sibling, side = stack.pop()
            ptr = self.cell(sibling, ptr, 0) if side else self.cell(ptr, sibling, 0)
            self.cost += self.parent
        assert (stack.top, stack.next) == (0, 1)
        assert (stack.data[0], stack.data[stack.end:]) == stack.guard
        assert stack.cost-before == self.h*(2*self.build+1) <= 2*(self.cost-start)
        assert self.next-cursor == (self.h+1)*self.stride
        assert self.cost-start <= self.build+self.h*self.rate
        self.versions.append((root, ptr, key, x, y))
        return ptr

    def descend(self, ptr, key):
        for i in range(self.h):
            ptr = self.follow(ptr, key >> i & 1)
        return ptr

    def terminal(self, ptr):
        return self.nonzero(ptr) and bool(self.word(self.add(ptr, 2*self.A), 1))

    def probe(self, root, key):
        start = self.cost
        found = self.terminal(self.descend(root, key))
        assert self.cost-start <= (self.h+1)*self.step
        return found

    def source(self, root, key):
        start = self.cost
        ptr = self.descend(root, key)
        seen, head = self.follow(ptr, 0), self.follow(ptr, 1)
        found = self.terminal(ptr)
        assert self.cost-start <= (self.h+3)*self.step
        return found, seen, head

    def present(self, root, key):
        return self.source(root, key)[0]

    def edge(self, root, x, y):
        start = self.cost
        found = self.probe(self.source(root, x)[1], y)
        assert self.cost-start <= (2*self.h+4)*self.step
        return found

    def keys(self, root, key, stats):
        start, result = self.cost, []
        head = self.source(root, key)[2]
        step = self.cost-start
        while self.nonzero(head):
            assert len(result) < self.n
            y = self.field(head, 0)
            check, fee = adc(self.A, y, (1 << self.A)-1-self.n, 1)
            self.cost += fee+1
            assert not check >> self.A
            result.append(y)
            head = self.field(head, 1)
        assert self.cost-start == step+2*len(result)*(self.A+1+self.fee)+self.A+1
        stats.update(opens=1, keys=len(result), key_charge=self.cost-start)
        return result

    def pack(self, row, target=None):
        head = seen = 0
        for key in reversed(row):
            ok = target is None or self.probe(target, key)
            duplicate = self.probe(seen, key)
            self.log.update(scanned=1, duplicates=duplicate, rejected=not ok,
                            logical=2*(self.h+1)+1)
            self.cost += 1
            if ok and not duplicate:
                seen = self.insert(seen, key, 0, 0)
                head = self.cell(key, head, 0)
                self.log.update(accepted=1, logical=self.h+1)
        self.lists.append((head, seen, row, target))
        return seen, head

    def panel(self, rows, s, t):
        start, cursor, logical = self.cost, self.next, self.log['logical']
        target, _ = self.pack(t)
        root = 0
        for x in reversed(s):
            seen, head = self.pack(rows[x], target)
            root = self.insert(root, x, seen, head)
            self.log.update(sources=1, logical=self.h+2)
            self.cost += 1
        units = self.log['logical']-logical
        assert self.next-cursor <= units*self.stride
        assert self.cost-start <= units*self.rate
        return root

    def audit(self):
        """Check every copy, including unreachable versions, after all writes."""
        for ptr, record in self.cells.items():
            fields = [sum(self.data[k+i] << i for i in range(self.A))
                      for k in (ptr, ptr+self.A)]
            assert (*fields, self.data[ptr+2*self.A]) == record
        for old, new, key, x, y in self.versions:
            for i in range(self.h):
                side = key >> i & 1
                before = self.cells[old] if old else (0, 0, 0)
                after = self.cells[new]
                assert before[2] == after[2] == 0
                assert before[1-side] == after[1-side]
                assert after[side] == new-self.stride
                old, new = before[side], after[side]
            assert self.cells[new] == (x, y, 1)

        def member(root, key):
            for i in range(self.h):
                root = self.cells[root][key >> i & 1] if root else 0
            return bool(root and self.cells[root][2])

        for head, seen, row, target in self.lists:
            expected = list(dict.fromkeys(reversed(row)))[::-1]
            if target is not None:
                expected = [y for y in expected if member(target, y)]
            for key in expected:
                y, head, tag = self.cells[head]
                assert y == key and tag == 0
            assert head == 0
            assert [x for x in range(self.n) if member(seen, x)] == sorted(expected)

        nodes = self.log['accepted']*(self.h+2)+self.log['sources']*(self.h+1)
        assert nodes == len(self.cells) <= self.log['logical'] <= self.bound//2
        assert self.data[0] == self.old[0][0] and self.data[self.next:] == self.old[0][self.next:]
        frames = self.h*len(self.versions)
        assert self.stack.cost == frames*(2*self.build+1) <= 2*self.cost
        self.log.update(nodes=nodes, versions=len(self.versions), node_limit=self.bound,
                        frames=frames, stack_fee=self.stack.cost)


def prepare(raw, panels, allowance, slots, rng, stats):
    tree = Paths(len(raw), allowance, slots, rng)
    rows = [sorted(set(row)) for row in raw]
    roots = [tree.panel(rows, s, t) for s, t in panels]
    tree.audit()
    pos, start = 0, tree.cost
    for root in roots:
        _, pos = tree.transfer(pos, root)
    assert tree.roots[pos:] == tree.old[1][pos:]
    assert tree.cost-start == len(roots)*tree.fee
    stats.update(tree.log)
    stats['peak_bits'] = max(stats['peak_bits'], tree.stack.end)
    stats.update(panels=len(roots), construction=start, root_write=tree.cost-start)
    tree.image = bytes(tree.data), bytes(tree.roots)
    return tree


def reopen(tree, panels, stats):
    pos, start, opened = 0, tree.cost, {}
    for key in panels:
        root, pos = tree.transfer(pos)
        opened[key] = root
    assert pos == len(panels)*tree.A and tree.cost-start == len(panels)*tree.fee
    stats.update(roots=len(panels), root_read=tree.cost-start)
    return opened


def verify(raw, panels, allowance, slots, rng, stats):
    tree = prepare(raw, panels, allowance, slots, rng, stats)
    opened = reopen(tree, panels, stats)
    start = tree.cost
    for (s, t), root in opened.items():
        for x, row in enumerate(raw):
            expected = sorted(set(row).intersection(t)) if x in s else []
            assert tree.present(root, x) == (x in s)
            assert tree.keys(root, x, stats) == expected
            stats.update(masks=1, present_empty=x in s and not expected)
            for y in range(len(raw)):
                assert tree.edge(root, x, y) == (y in expected)
                stats.update(pairs=1, hits=y in expected)
    assert tree.image == (tree.data, tree.roots)
    stats.update(read_charge=tree.cost-start)


def stress(rng, stats):
    """Exercise the duplicate branch before cleaning and repeated source updates."""
    for n in (1, 2, 3, 4, 5, 8, 9, 16, 17):
        h = depth(n)
        s = rng.choices(range(n), k=2*n)+list(range(n))
        t = rng.choices(range((n+1)//2), k=3*n)
        rows = [rng.choices(range(n), k=4*n) for _ in range(n)]
        cost = (len(t)+sum(len(rows[x]) for x in s))*(3*(h+1)+1)+len(s)*(h+2)
        tree = Paths(n, 2*cost, 1, rng)
        root = tree.panel(rows, s, t)
        tree.audit()
        stats.update(tree.log)
        stats['peak_bits'] = max(stats['peak_bits'], tree.stack.end)
        stats['construction'] += tree.cost
        for x, row in enumerate(rows):
            keys = [y for y in list(dict.fromkeys(reversed(row)))[::-1] if y in t]
            assert tree.present(root, x) and tree.keys(root, x, stats) == keys
            assert all(tree.edge(root, x, y) == (y in keys) for y in range(n))
        stats.update(cases=1)
    assert stats['duplicates'] and stats['rejected']


def signed(rng, stats):
    """Inject the new three operations into the signed prime loop."""
    pad, build = delivery.padded, delivery.build
    tree = None

    def restored(raw, *args):
        return pad(fixture.restore(raw, rng, stats), *args)

    def install(raw, order, ledger):
        nonlocal tree
        assert tree is None
        panels = list(route(raw, order, ledger))
        tree = prepare(raw, panels, 2*ledger['route_limit'], 8*len(raw), rng, stats)
        assert tree.log['logical']+3*sum(len(s) for s, _ in panels) == ledger['route']
        return panels

    def linked(ext, seq, p, panels, banks, tensor, counts):
        opened = reopen(tree, panels, stats)
        sources = {frozenset(s): root for (s, _), root in opened.items()}
        targets = {root: set(t) for (_, t), root in opened.items()}
        assert len(sources) == len(targets) == len(opened)

        class Row:
            def __init__(self, root, x):
                self.root, self.x = root, x

            def __getitem__(self, field):
                if field == 1:
                    return self
                assert field == 0
                keys = tree.keys(self.root, self.x, stats)
                assert keys == sorted(targets[self.root].intersection(ext[self.x]))
                return keys

        def lookup(obj, key, h):
            assert h == tree.h
            if isinstance(obj, Row):
                hit = tree.edge(obj.root, obj.x, key)
                assert hit == (key in targets[obj.root] and key in ext[obj.x])
                stats.update(pairs=1, hits=hit)
                return True if hit else None
            return Row(obj, key)

        class Filter(set):
            def __and__(self, shore):
                if not isinstance(shore, Filter):
                    return super().__and__(shore)
                root = sources[frozenset(shore)]
                selected = {x for x in self if tree.present(root, x)}
                assert selected == super().__and__(shore)
                stats.update(masks=len(self), kept=len(selected))
                return selected

        indegree = {y: sum(y in row for row in ext) for y in seq}
        expected = 0
        for s, t in panels:
            width = rank([ext[x] for x in s], t, banks.word.q)
            volume = sum(len(set(ext[x])) for x in s)+sum(indegree[y] for y in s+t)
            expected += p*width*volume
        prior, start = stats['masks'], tree.cost
        with patch.object(delivery.net, 'set', Filter, create=True), \
                patch.object(delivery, 'fetch', lookup):
            program = build(ext, seq, p, opened, banks, tensor, counts)
        stats.update(rounds=1, read_charge=tree.cost-start)
        assert stats['masks']-prior == expected
        assert stats['opens'] == counts['opens'] and stats['pairs'] == counts['probes']
        assert stats['root_read'] == stats['rounds']*stats['root_write']
        assert tree.image == (tree.data, tree.roots)
        return program

    with patch.object(delivery, 'padded', restored), patch.object(delivery, 'route', install), \
            patch.object(delivery, 'build', linked):
        delivery.main()
    assert stats['rounds'] == 17
    stats.update(width=tree.A, tree_bits=tree.end, root_bits=tree.limit)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rng = Random(182503)
    with patch.object(fixture, 'verify', verify):
        for test in (fixture.rectangles, fixture.hosts, stress, signed):
            stats = Counter()
            test(rng, stats)
            if test == fixture.rectangles:
                assert stats['rectangles'] == 689
            elif test == fixture.hosts:
                assert stats['hosts'] == 28 and stats['repeated'] and stats['reordered']
            print(test.__name__, ' '.join(f'{k}={stats[k]}' for k in sorted(stats)), flush=True)
