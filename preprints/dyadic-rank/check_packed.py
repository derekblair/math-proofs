"""Check packing, capacity and signed sweeps with two shared job arrays.

Run with python3 -B and assertions enabled. Only the comparison oracle
expands a formula. The consumer has a template, headers and a flat buffer.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import chain, product

from check_archive import c
from check_compact import more_cases
from check_controller import retreat
from check_direct import adc, before
from check_discovery import checked_pairs
from check_joint import cases
from check_overlay import Overlay, check, exhaustive
from check_pair import factor, stress
from check_segments import advance
from check_template import Loop, compare_programs, dimensions, pattern


def transfer(address, data):
    return address+data+1


@dataclass(frozen=True)
class Prices:
    bits: int
    packing: int
    emission: int
    length: int


def prices(g, L, p, e, u):
    """Evaluate the formulas at actual counts or at the walk bounds."""
    H, D = 2*g, 3*g
    fixed, repeated, loops = dimensions(p)
    length = fixed*e+repeated*u
    image_rate = g+1+transfer(D, g)+D+L+1
    header_rate = 2*g+1+transfer(H, 2*g+D)+H+1+2*(L+1)+1
    packing = 1+u*image_rate+e*header_rate
    read_rate = 2*D+transfer(D, g)+2
    header_read = 2*H+transfer(H, 2*g+D)
    emission = H+e*header_read+length+loops*e+loops*(u*read_rate+e*(D+1))
    assert emission <= H+e*header_read+(2+read_rate)*length
    previous = e+length+loops*(e+u)+loops*(u*(4*g+1)+e*(g+1))
    premium = 2*g+11*g*e+loops*((6*g+1)*u+2*g*e)
    assert emission == previous+premium
    return Prices(e*(2*g+D)+u*g, packing, emission, length)


class Packed(Overlay):
    """Append each image once. A header stores the end of its interval."""

    def __init__(self, n, p, jobs, stats):
        self.n = n
        self.base = (p+2)*n
        self.cells = self.base+3*p+2
        self.blocks = pattern(p)
        fixed, repeated, loops = dimensions(p)
        coeff = factor(p, 2)+7
        self.capacity = (n+1)*coeff
        self.width = L = c(self.capacity+1)
        self.g = g = c(n+1)
        H, D = 2*g, 3*g
        assert n*n < 1 << H and n**3 < 1 << D
        self.headers, self.data = [], []
        e = end = high = longest = 0
        fee = 1  # Final outer list tag
        for x, y, images in jobs:
            assert 0 <= x < n and 0 <= y < n and e == len(self.headers)
            start, top = end, fixed+1
            fee += 2*g+1+1  # Source header and outer branch
            for a in images:
                assert end == len(self.data) and 0 <= a < n
                self.data.append(a)
                end = advance(D, end)
                top = adc(L, top, repeated)
                assert end < 1 << D and top < 1 << L
                fee += g+1+transfer(D, g)+D+L+1
            d = end-start
            assert d <= n and top == fixed+1+repeated*d <= (d+1)*coeff
            longest = max(longest, d)
            if before(L, high, top):
                high = top
            fee += 1+2*(L+1)  # Last inner tag and maximum
            word = ((x << g | y) << D) | end
            assert word < 1 << (2*g+D)
            self.headers.append(word)
            e = advance(H, e)
            assert e < 1 << H
            fee += transfer(H, 2*g+D)+H

        assert e == len(self.headers) <= n*n and end == len(self.data) <= n*e
        self.depth = high
        self.length = e*fixed+end*repeated
        self.bound = (e+end)*coeff
        assert high == (fixed+1+repeated*longest if e else 0)
        assert high <= min(fixed+repeated*n+1, self.length+e)
        assert high <= min(self.capacity, self.length+e) and self.length+e <= self.bound
        self.price = prices(g, L, p, e, end)
        assert fee == self.price.packing
        assert self.price.bits == len(self.headers)*(2*g+D)+len(self.data)*g
        self.scans, self.visits = e*loops, end*loops
        stats.update(hosts=1, empty=not e, pairs=e, instructions=self.length,
                     occupied=high, reserved=self.capacity, payload_bits=self.price.bits,
                     pack_fee=fee, size_additions=end, old_size_ticks=self.length+e,
                     template=fixed+repeated+loops, pass_fee=self.price.emission)

    def reverse_range(self, lo, end, counts):
        """Restart at the exclusive end, never reading the preceding bucket."""
        D = 3*self.g
        assert 0 <= lo <= end <= len(self.data)
        i = end
        fee = 0
        while True:
            fee += D+1
            if not before(D, lo, i):
                assert i == lo
                counts.update(scans=1, visits=end-lo, fee=fee)
                return
            pos = retreat(D, i)
            assert pos == i-1 and lo <= pos < end
            i = pos
            fee += D+1+transfer(D, self.g)
            yield self.data[i]

    def bind(self, x, y, lo, end, counts):
        def resolve(op, a=None):
            tag, s, arg = op
            j = self.base+s
            if tag == 'const':
                return tag, j, arg, None
            if tag == 'load':
                assert (arg < 2) == (a is None)
                vertex = x if arg == 0 else y if arg == 1 else a
                return 'mul', j, j, arg*self.n+vertex
            assert tag in ('add', 'mul')
            return tag, j, j, j+1

        headers = size = 0
        for block in self.blocks:
            size += 1
            if isinstance(block, Loop):
                headers += 1
                yield resolve(('const', block.offset, 0))
                for a in self.reverse_range(lo, end, counts):
                    for op in block.body:
                        size += 1
                        yield resolve(op, a)
                    size += 1
                    yield resolve(('add', block.offset, None))
            else:
                yield resolve(block)
        counts.update(instructions=size, fee=size+headers)

    def programs(self, stats):
        g = self.g
        H, D = 2*g, 3*g
        i = lo = 0
        counts = Counter()
        while True:
            counts['fee'] += H  # runParts already pays for each branch.
            if not before(H, i, len(self.headers)):
                assert i == len(self.headers) and lo == len(self.data)
                break
            assert i < len(self.headers)
            key, end = divmod(self.headers[i], 1 << D)
            x, y = divmod(key, 1 << g)
            assert x < self.n and y < self.n and lo <= end <= len(self.data)
            i = advance(H, i)
            counts['fee'] += transfer(H, 2*g+D)+H
            yield self.bind(x, y, lo, end, counts)
            lo = end
        assert counts['instructions'] == self.length
        assert counts['scans'] == self.scans and counts['visits'] == self.visits
        assert counts['fee'] == self.price.emission
        stats.update(emission_fee=counts['fee'], scans=counts['scans'], visits=counts['visits'])


def checked_plan(graph, p, stats):
    local = Counter()
    pairs = checked_pairs(graph, p, local)
    plan = Packed(len(graph), p, pairs, stats)
    compare_programs(plan, p, pairs)
    if p:
        walks = local['walks']
        assert len(plan.headers) <= walks//p and len(plan.data) <= walks
        limit = prices(plan.g, plan.width, p, walks//p, walks)
        assert plan.price.bits <= limit.bits and plan.length <= limit.length
        assert plan.depth <= limit.length+walks//p
        assert plan.price.packing <= limit.packing and plan.price.emission <= limit.emission
    else:
        assert not plan.data and len(plan.headers) == plan.n*(plan.n-1)
        limit = plan.price
    stats.update(local)
    g, L = plan.g, plan.width
    e, u = len(plan.headers), len(plan.data)
    loops = dimensions(p)[2]
    survey = 1+(plan.length+e)*L+e*(2*(L+1)+1)
    old_pass = e+plan.length+loops*(e+u)+loops*(u*(4*g+1)+e*(g+1))
    stats.update(previous_pass=old_pass, previous_setup=survey+2*(e+u)+old_pass)
    stats.update(bits_limit=limit.bits, pack_limit=limit.packing, pass_limit=limit.emission)
    return plan


def boundaries():
    """Test the full n² and n³ bounds, including width zero and repeated ends."""
    stats = Counter()
    for n in sorted({2**k+r for k in range(6) for r in (-1, 0, 1)}):
        for full in (False, True):
            jobs = [(x, y, range(n if full else (x+y) % (n+1)))
                    for x, y in product(range(n), repeat=2)]
            plan = Packed(n, 2, jobs, stats)
            assert len(plan.headers) == n*n
            if full:
                assert len(plan.data) == n**3
            compare_programs(plan, 2, jobs)
    jobs = [(0, 1, a) for a in ((), (2, 3, 2), (), (), (1,), (), (3, 3), ())]
    for p in range(5):
        plan = Packed(4, p, jobs, stats)
        compare_programs(plan, p, jobs)
    print('boundaries', stats)


def signed(inputs):
    stats = Counter()
    for case in inputs:
        local = Counter()
        check(*case, local, None, checked_plan)
        assert local['emission_fee'] == local['sweeps']*local['pass_fee']
        previous = local['previous_setup']+local['sweeps']*local['previous_pass']
        current = local['pack_fee']+local['emission_fee']
        local.update(previous_total=local['template']+previous,
                     packed_total=local['template']+current,
                     previous_emission=local['sweeps']*local['previous_pass'],
                     lower_setup=local['pack_fee'] < local['previous_setup'],
                     lower_total=current < previous, equal_total=current == previous)
        local['emission_limit'] = local['sweeps']*local['pass_limit']
        assert local['emission_fee'] <= local['emission_limit']
        assert local['images'] == local['size_additions']
        assert local['occupied'] == local['initialized']
        stats.update(local)
    assert stats['hosts'] == stats['discoveries'] == stats['initializations']
    assert stats['sweeps'] == stats['reciprocals'] == stats['openings']
    assert stats['entries'] == stats['output_words'] and stats['scalings'] == stats['queries']
    return stats


def main():
    boundaries()
    previous = signed(chain(cases(), more_cases()))
    print('previous', previous)
    further = signed(stress())
    print('stress', further)
    print('signed', previous+further)
    exhaustive(checked_plan)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()
