"""Finite controls for binary-sized positions and nonadaptive one-bit rows."""

from collections import Counter
from itertools import product

from jump_bank_mail_replay import measure, questions
from jump_clause_replay import models


def read(xs, index):
    # Only the capped position goes to the list primitive.
    i = min(index, len(xs))
    return xs[i] if i < len(xs) else 0


def unpack(xs):
    return sum(bit << i for i, bit in enumerate(xs))


def boundaries(stats):
    values = set(range(1024))
    for i in (16, 63, 128, 255, 512, 1024, 2048):
        values.update((2**i-1, 2**i, 2**i+1, 2**i+2**(i//2)))
    for a in sorted(values):
        word = list(map(int, reversed(format(a, 'b')))) if a else []
        w = len(word)
        for i in [*range(w+2), 1 << 64, (1 << 1024)-1, 1 << 4096]:
            assert read(word, i) == (a >> i) & 1
            stats['probes'] += 1
            stats['large'] += i >= 1 << 64
            stats['max index bits'] = max(stats['max index bits'], i.bit_length())
        for width in sorted({0, max(w-1, 0), w, w+7}):
            row = [read(word, i) for i in range(width)]
            assert unpack(row) == a % (1 << width)
            assert (unpack(row) == a) == (w <= width)
            stats['short' if w > width else 'sufficient'] += 1
    stats['values'] = len(values)


def batches(stats):
    def key(target):
        (n, matrix), (deletion, optimum) = target
        return n, tuple(map(tuple, matrix)), tuple(deletion), optimum

    counts, tagged = {}, []
    for n in range(6):
        for target, a in questions(n):
            counts[key(target)] = a
            tagged.append((len(tagged) % 17, target))
    assert len(counts) == len(tagged) == 408
    stats['lifts'] = len(counts)

    def oracle(target, i):
        # Each call returns a Boolean and sees only its own instance and position.
        return counts[key(target)] // (2**i) % 2 == 1

    for batch in ([], tagged[:1], tagged, tagged[::-1]+tagged+[tagged[-1]]):
        rows = []
        for q in batch:
            target = q[1]
            n = target[0][0]
            rows.append((q, [(target, i) for i in range(n*n+1)]))
        size = measure(batch)[0]
        calls = sum(len(ps) for _, ps in rows)
        assert calls <= size
        assert measure(rows)[0] <= size*(2*size+5)
        replies = [(q, [int(oracle(y, i)) for y, i in ps]) for q, ps in rows]
        assert measure(replies)[0] <= 4*size
        assert [q for q, _ in replies] == batch
        for q, digits in replies:
            count = counts[key(q[1])]
            assert unpack(digits) == count
            assert digits[count.bit_length():] == [0]*(len(digits)-count.bit_length())
            stats['padding'] += len(digits)-count.bit_length()
        stats['batches'] += 1
        stats['occurrences'] += len(batch)
        stats['calls'] += calls


def formulas(stats):
    # Independent model counts for unit clauses and unrestricted variables.
    for n in range(7):
        for fixed in product((None, False, True), repeat=n):
            clauses = [((i, sign),) for i, sign in enumerate(fixed) if sign is not None]
            for k in range(n+2):
                a = sum(models(n, k, clauses).values())
                word = list(map(int, reversed(format(a, 'b')))) if a else []
                assert unpack([read(word, i) for i in range(n+1)]) == a
                assert read(word, 2**4096) == 0
                stats['formulas'] += 1
                stats['zero'] += not word


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    for check in (boundaries, batches, formulas):
        stats = Counter()
        check(stats)
        print(check.__name__, dict(sorted(stats.items())))
