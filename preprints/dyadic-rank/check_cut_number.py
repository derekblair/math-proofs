"""Check register numbers, renaming, packed sweeps and fees with python3 -B.

Independent forward Jacobians check the reverse pass after relabeling.
The fee counts numbering only. All image comparisons and reference
permutations are outside that schedule.
"""
from collections import Counter
from itertools import permutations, product
from random import Random

from check_archive import c
from check_bias_readback import adc, flatten, locate
from check_cut_chain import compile_chain
from check_cut_file import File
from check_cut_guard import Registers
from check_cut_records import Slice, dirty, lower, rise, tangent
from check_cut_source import save, scan
from check_cut_synth import alphabet


class Layout:
    def __init__(self, n, p, k):
        self.n, self.p, self.k = n, p, k
        self.s = (p+2)*n
        self.size = self.s+k+1
        self.a = c(self.size)
        self.base = 1 << self.a
        r, u = self.s.bit_length(), (p+2).bit_length()
        self.address = u+2*r*u+r
        self.index = r*(n.bit_length()+1)+u
        roles = [('end', 0), ('end', 1)]+[('middle', i) for i in range(p)]
        self.names = [(role, x) for role in roles for x in range(n)]
        self.names += [('scratch', i) for i in range(k+1)]
        assert len(self.names) == self.size and self.s < self.base

    def label(self, name):
        if name[0] == 'scratch':
            j, fee = adc(self.a, self.s, name[1])
            fee += self.address
        else:
            j, fee = flatten(name, self.n, self.p)
            fee += self.a
        assert j < self.size and fee == self.address+self.a
        return j, fee+1

    def cut(self, j):
        mask = 0
        for i in range(self.a):
            mask |= (1-(self.s >> i & 1)) << i
        word, fee = adc(self.a, j, mask, 1)
        assert (word < self.base) == (j < self.s)
        return word, self.a+fee+1

    def back(self, j):
        word, fee = self.cut(j)
        if word < self.base:
            name, columns = locate(j, self.n, self.p)
            return name, fee+columns
        slot = word % self.base
        assert slot == j-self.s <= self.k
        return ('scratch', slot), fee+self.index

    def hot(self, j):
        word, fee = self.cut(j)
        zero, columns = adc(self.a, word % self.base, self.base-1)
        return int(word >= self.base and zero < self.base), fee+columns+1

    def bound(self, L, t):
        a = c(self.s+L)
        label = self.address+a+1
        reset = (self.s+L)*(5*a+3+self.index)
        return 3*L*label+t*(reset+self.s*label)


def census():
    stats = Counter()
    for n, p, k in product(range(9), range(6), (*range(11), 15, 16, 31, 32, 63, 64)):
        u = Layout(n, p, k)
        reset = 0
        for j, name in enumerate(u.names):
            assert u.label(name) == (j, u.address+u.a+1)
            key, inverse = u.back(j)
            seed, one = u.hot(j)
            assert key == name and seed == int(name == ('scratch', 0))
            assert inverse == 2*u.a+1+u.index and one == 3*u.a+2
            reset += inverse+one
        L = k+1
        assert reset == u.size*(5*u.a+3+u.index)
        for t in (0, 1, 4):
            exact = 3*L*(u.address+u.a+1)+t*(reset+u.s*(u.address+u.a+1))
            assert exact == u.bound(L, t) < u.bound(L+1, t)
        stats.update(layouts=1, registers=u.size, zero_width=u.a == 0,
                     empty=u.s == 0, full=u.size == u.base, fees=6)
    print("Address and seed census", dict(stats))


def rename(code, e):
    return [(op, e[j], u, None) if op == 'const' else (op, e[j], e[u], e[v])
            for op, j, u, v in code]


def move(x, e):
    moved = [None]*len(x)
    for j, v in enumerate(x):
        moved[e[j]] = v
    return moved


def sweep(code, q, x, out):
    z, stack = list(x), []
    for op, j, u, v in code:
        if op == 'const':
            z[j] = u % q
            stack.append((j, ()))
        else:
            a, b = z[u], z[v]
            z[j] = (a+b if op == 'add' else a*b) % q
            stack.append((j, ((u, 1), (v, 1)) if op == 'add' else ((u, b), (v, a))))
    grad = [int(i == out) for i in range(len(x))]
    for j, edges in reversed(stack):
        g, grad[j] = grad[j], 0
        for i, w in edges:
            grad[i] = (grad[i]+g*w) % q
    return z, grad


def conjugation():
    stats, ids = Counter(), range(3)
    for code in product(alphabet(2, 0), repeat=2):
        stats.update(tapes=1, same_source=any(u == v for _, _, u, v in code),
                     overwrite=any(v is not None and j in (u, v) for _, j, u, v in code),
                     triple=any(j == u == v for _, j, u, v in code))
        for x, out in product(product(range(2), repeat=3), ids):
            z, grad = tangent(code, 3, x, out)
            stats['zero_nonzero_partial'] += sum(not a and g != 0 for a, g in zip(x, grad, strict=True))
            for e in permutations(ids):
                y, pull = sweep(rename(code, e), 3, move(x, e), e[out])
                assert y == move(z, e) and pull == move(grad, e)
                stats['comparisons'] += 1
    print("Two gates, all binary inputs, outputs and permutations at three", dict(stats))


def number_code(u, code):
    numbered, fee = [], 0
    for op, j, x, y in code:
        ids = (j, j, j) if op == 'const' else (j, x, y)
        dst, left, right = (u.label(u.names[i]) for i in ids)
        fee += dst[1]+left[1]+right[1]
        numbered.append((op, dst[0], x, None) if op == 'const' else (op, dst[0], left[0], right[0]))
    return numbered, fee


def packed(u, code, qs, rng, stats):
    # old[j] is the former interpreter's semantic identifier at address j.
    old = list(range(u.size))
    rng.shuffle(old)
    if u.size > 1 and old[u.s] == u.s:
        i = (u.s+1) % u.size
        old[i], old[u.s] = old[u.s], old[i]
    number = {key: j for j, key in enumerate(old)}
    translated = rename(code, old)
    numbered, fee = number_code(u, code)
    m, a = len(code)+1, u.a
    end = m*(3+3*a)
    image = dirty(rng, end+11)
    src = File(image, 0, end.bit_length(), m, 3+3*a)
    ref = File(image[:], 0, end.bit_length(), m, 3+3*a)
    assert save(src, a, numbered) == save(ref, a, rename(translated, number))
    assert src.data == ref.data and fee == len(code)*3*(u.address+a+1)
    frozen = image[:]
    b = max((q-1).bit_length() for q in qs)
    frames = dirty(rng, m*(2+3*a+2*b)+19)
    data = dirty(rng, u.size*b+13)
    reg = Registers(data, 0, (u.size*b).bit_length(), u.size, b)
    guard, guard2 = data[reg.end:], frames[-19:]
    for q in qs:
        x = [rng.randrange(q) for _ in u.names]
        z, grad = tangent(translated, q, move(x, old), old[u.s])
        values = dict(zip(u.names, x, strict=True))
        bank = Slice(frames, 0, (len(frames)-19).bit_length(), m, a, b)
        scan(src, bank, q)
        for j in range(u.size):
            key, columns = u.back(j)
            reg.put(j, values[key])
            fee += columns
        pos, _ = rise(bank, q, reg, 0, m)
        assert pos+1 == m and reg.view() == [z[i] for i in old]
        for j in range(u.size):
            bit, columns = u.hot(j)
            reg.put(j, bit)
            fee += columns
        lower(bank, q, reg, pos, m+1)
        assert reg.view() == [grad[i] for i in old]
        for name in u.names[:u.s]:
            j, columns = u.label(name)
            assert reg.read(j) == grad[old[j]]
            fee += columns
        assert image == frozen and data[reg.end:] == guard and frames[bank.end:] == guard2
    assert src.reads == m*len(qs)
    L, t = max(len(code), u.k+1), len(qs)
    assert fee == 3*len(code)*(u.address+a+1)+t*(u.size*(5*a+3+u.index)+u.s*(u.address+a+1))
    assert fee <= u.bound(L, t) < u.bound(2*L, t)
    stats.update(programs=1, moved_answer=old[u.s] != u.s, rounds=t, site_reads=t*u.s,
                 executed=t*len(code), charged=fee, allowance=u.bound(L, t))


def main():
    census()
    conjugation()
    rng, stats = Random(182961), Counter()
    for n, p, k in ((0, 0, 0), (0, 3, 7), (1, 0, 0), (1, 1, 1), (2, 3, 5), (4, 2, 7)):
        u = Layout(n, p, k)
        ids = range(u.size)
        for length in (0, 1, 3, 16, 31):
            code = []
            for _ in range(length):
                op = rng.choice(('const', 'add', 'mul'))
                pair = (rng.choice((-1, 0, 1)), None) if op == 'const' else rng.choices(ids, k=2)
                code.append((op, rng.choice(ids), *pair))
            packed(u, code, (2, 3, 17), rng, stats)
    raw = [[1, 2, 3, 1], [2, 3], [3], []]
    code, k = compile_chain(raw, 1, Counter())
    packed(Layout(4, 1, k), code, (3, 17), rng, stats)
    print("Direct source and packed register passes", dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
