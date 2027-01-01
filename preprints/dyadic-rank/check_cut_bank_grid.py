"""Run with python3 -B. Generate grid tags and local operands by counted loops.

The producer takes dimensions and two tables of normalized coefficient
words. It sweeps the depths in both directions, with no formula objects
or recursion. Only the oracle constructs formulas. The counts describe
the token interface. Stream length uses three bits per tag and a uniform
local number on each copy, with width fixed per table. Tensor preparation,
index arithmetic, allocation and physical transmission are outside the fee.
"""
from collections import Counter

from check_cut_bank_layers import tokens as reference
from check_cut_layers import Layers
from check_tiled import coefficients


# Three-bit tags. A copy is followed by its local input number.
ZERO, ONE = (1, None), (2, None)
UP, ADD, MUL, END = ((i, None) for i in range(4, 8))


def padding(d, z, e, cols, n, rows):
    for row in range(rows):
        tile, ij = divmod(row, n*n)
        i, j = divmod(ij, n)
        side, tile = divmod(tile, rows//(2*n*n))
        a, b = divmod(tile, cols)
        if i >= d or j >= d:
            yield ZERO
        elif side == 0 and a*d+j < z:
            yield 3, i*z+a*d+j
        elif side == 1 and a*d+i < z and b*d+j < e:
            yield 3, d*z+(a*d+i)*e+b*d+j
        else:
            yield ZERO
        yield UP
    yield END


def mixture(words, bits, batch, n, rows, pre):
    h = n//4
    for row in range(rows):
        if pre:
            block, uv = divmod(row, h*h)
            u, v = divmod(uv, h)
            x, branch = divmod(block, 48)
            start = (48*(x//batch)+branch)*16
        else:
            x, ij = divmod(row, n*n)
            i, j = divmod(ij, n)
            start = (4*(i//h)+j//h)*48
            u, v = i%h, j%h
        yield ZERO
        for t in reversed(range(16 if pre else 48)):
            if pre:
                i, j = divmod(t, 4)
                key = (x*n+i*h+u)*n+j*h+v
            else:
                key = ((48*x+t)*h+u)*h+v
            yield UP
            # Open all doubling products, then close from the high bit down.
            word = words[start+t]
            for _ in range(bits):
                yield ONE
                yield UP
                yield ONE
                yield ADD
                yield UP
            yield ZERO
            for bit in reversed(range(bits)):
                yield MUL
                if word >> bit & 1:
                    yield UP
                    yield ONE
                    yield ADD
            yield UP
            yield 3, key
            yield MUL
            yield ADD
        yield UP
    yield END


def scalar(batch):
    for x in range(batch):
        yield 3, x
        yield UP
        yield 3, batch+x
        yield MUL
        yield UP
    yield END


def collect(d, e, blocks, cols, n):
    for row in range(d*e):
        i, j = divmod(row, e)
        b, v = divmod(j, d)
        yield ZERO
        for a in reversed(range(blocks)):
            yield UP
            yield 3, ((a*cols+b)*n+i)*n+v
            yield ADD
        yield UP
    yield END


def mix_size(words, bits, rows):
    ones = 0
    for word in words:
        assert 0 <= word < 1 << bits
        for bit in range(bits):
            ones += word >> bit & 1
    return rows+len(words)*(4*bits+5)+2*ones


def passes(d, z, e, bits, pre, post):
    """Each descriptor gives input count, result width, gate count and stream."""
    n = 1
    while n < d:
        n *= 4
    blocks, cols = (z+d-1)//d, (e+d-1)//d
    batch = blocks*cols
    rows = 2*batch*n*n
    cost = rows+d*z*cols+z*e
    yield d*z+z*e, rows, cost, padding(d, z, e, cols, n, rows)
    before = mix_size(pre, bits, 96)
    after = mix_size(post, bits, 16)
    while n > 1:
        repeats = batch*(n//4)**2
        rows = 96*repeats
        yield 2*batch*n*n, rows, before*repeats, mixture(pre, bits, batch, n, rows, True)
        batch *= 48
        n //= 4
    yield 2*batch, batch, 5*batch, scalar(batch)
    while n < d:
        batch //= 48
        repeats = batch*n*n
        n *= 4
        rows = batch*n*n
        yield 48*repeats, rows, after*repeats, mixture(post, bits, batch, n, rows, False)
    assert batch == blocks*cols
    yield batch*n*n, d*e, d*e*(1+3*blocks), collect(d, e, blocks, cols, n)


class Oracle(Layers):
    """Run the existing recursive table supplier with local input numbering."""
    def __init__(self, size, q, b, tensor, stats, producer):
        super().__init__(size, q, b, tensor, stats)
        self.producer = producer
        self.slots = size
        self.tables = 0

    def table(self, formulas, width, exact):
        slots, rows, cost, stream = next(self.producer)
        assert (slots, rows, cost) == (self.slots, width, exact)
        counts = [0]*8
        cursor = 0
        peak = 0
        for event, expected in zip(stream, reference(formulas, range(slots)), strict=True):
            assert event == expected
            tag, key = event
            counts[tag] += 1
            if tag == 3:
                assert 0 <= key < slots
            elif tag == 4:
                cursor += 1
                peak = max(peak, cursor)
            elif tag in (5, 6):
                cursor -= 1
                assert cursor >= 0
        assert cursor == rows and peak <= cost and counts[7] == 1
        literals, copies, up = sum(counts[:3]), counts[3], counts[4]
        joins, tags = counts[5]+counts[6], sum(counts)
        assert up == joins+width == literals+copies
        assert literals+2*copies+joins == cost
        assert tags == 3*joins+2*width+1 <= 2*cost+1
        assert up+joins == cost-copies and 2*copies <= cost
        key_bits = max(0, slots-1).bit_length()
        self.stats.update(passes=1, rows=rows, tags=tags, copies=copies,
                          moves=up+joins, joins=joins, gates=cost, empty_tables=rows == 0,
                          stream_bits=3*tags+copies*key_bits)
        # These are peak local widths, excluding the absolute scratch base.
        for name, value in (('key_bits', key_bits), ('cursor_bits', peak.bit_length()),
                            ('row_bits', rows.bit_length()), ('cost_bits', cost.bit_length())):
            self.stats[name] = max(self.stats[name], value)
        self.tables += 1
        self.slots = width
        # Layers.grid and Layers.square use only the length for their budgets.
        self.ops = range(len(self.ops)+cost)
        return range(width)


def check(tensor, cases):
    stats = Counter()
    for q, b, d, z, e in cases:
        left, right, final = tensor
        pre = [x % q for row in left+right for x in row]
        scale = pow(16, -1, q)
        post = [x*scale % q for row in final for x in row]
        assert len(pre) == 96*16 and len(post) == 16*48
        size = d*z+z*e
        oracle = Oracle(size, q, b, tensor, stats, passes(d, z, e, b, pre, post))
        assert oracle.grid(range(size), d, z, e) == range(d*e)
        assert next(oracle.producer, None) is None
        assert oracle.tables == 2*(((d-1).bit_length()+1)//2)+3
        stats['word_bits'] = max(stats['word_bits'], b)
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    tables = coefficients()
    # Each tuple gives the prime, word width and three matrix dimensions.
    tests = {
        'empty': [(3, 2, 1, 0, 0), (5, 3, 3, 0, 4), (3, 2, 5, 6, 0), (17, 5, 8, 0, 7)],
        'tiles': [(3, 2, 1, 3, 4), (5, 4, 2, 3, 3), (17, 5, 3, 2, 4), (3, 2, 4, 4, 4)],
        'deep': [(3, 2, 5, 1, 1)],
    }
    for name, cases in tests.items():
        result = check(tables, cases)
        print(name, ' '.join(f'{k}={result[k]}' for k in sorted(result)), flush=True)
