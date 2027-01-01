"""Replay the ordinary-extension envelopes and the saved binary transcript.

Generate small interval batches. Count all minimum-jump lists on the lift
by last-vertex dynamic programming. Independently enumerate the ordinary
permutations after projection, retaining the deleted owners in the order.
The formula controls check the parameter arithmetic only.
"""

from collections import Counter
from itertools import permutations, product

from jump_anchor_replay import expand, numbered
from jump_modulator_replay import optima
from jump_pair_stars_replay import geometry, hasse, project, uniform
from jump_prime_batch_replay import csize, line, scan


def owners(deleted):
    names = [i // 2 for i in deleted]
    return [v for i, v in enumerate(names) if v not in names[i + 1:]]


def edges(matrix):
    return {(i, j) for i, row in enumerate(matrix) for j, bit in enumerate(row) if bit}


def send(q):
    _, ((size, matrix), deleted, _) = q
    n, rem = divmod(size, 2)
    assert rem == 0
    order = project(n, edges(matrix))
    smaller = [[(x, y) in order for y in range(n)] for x in range(n)]
    return q, ((n, smaller), owners(deleted))


def word(number):
    return [(number >> j) & 1 for j in range(number.bit_length())]


def reply(question):
    (n, matrix), deleted = question
    order = edges(matrix)
    assert uniform(hasse(n, order), deleted)
    # Enumerate position maps, one for each permutation of the owners.
    count = sum(all(pos[x] < pos[y] for x, y in order)
                for pos in permutations(range(n)))
    return word(count)


def restore(source, words):
    # Recompute the original tags, independently of the number of replies.
    return [(q, words[i] if i < len(words) else []) for i, (q, _) in enumerate(map(send, source))]


def lifted_bits(q):
    _, ((size, matrix), deleted, jumps) = q
    order = edges(matrix)
    forest, diameter = geometry(size, order, deleted)
    assert forest and diameter <= 4
    best, count, _ = optima(size, order)
    assert best == jumps and count > 0
    return q, [int(b) for b in reversed(bin(count)[2:])]


def check(questions, stats, *, anchors=None):
    envelopes = list(map(send, questions))
    outgoing = [small for _, small in envelopes]
    incoming = list(map(reply, outgoing))
    mail = restore(questions, incoming)
    assert csize(outgoing) <= csize(envelopes)
    assert csize(incoming) <= csize(mail)
    expected = list(map(lifted_bits, questions))
    assert mail == expected
    assert csize(mail) <= 2 * csize(questions)
    assert csize(envelopes) == csize(questions) + sum(csize(s) + 1 for _, s in envelopes)
    stats['batches'] += 1
    stats['empty batches'] += not questions
    for i, ((q, ((n, _), gone)), (saved, digits)) in enumerate(zip(envelopes, mail)):
        _, ((size, _), deleted, _) = q
        assert q == saved == questions[i] and 2 * n == size
        assert len(gone) == len(set(gone)) <= len(deleted)
        assert set(gone) == {v // 2 for v in deleted}
        assert digits[-1] == 1 and all(d in (0, 1) for d in digits)
        assert word(sum(d << j for j, d in enumerate(digits))) == digits
        if anchors is not None:
            assert gone == list(range(anchors)) and 2 * len(gone) == len(deleted)
            stats['halved deletion lists'] += 1
        stats['ordinary queries'] += 1
        stats['empty orders'] += n == 0
        stats['duplicates'] += q in questions[:i]
        stats['nonpalindromic words'] += digits != digits[::-1]
        stats['inner zeros'] += 0 in digits[1:-1]
        stats['largest lifted size'] = max(stats['largest lifted size'], size)
    return mail


def batches(stats):
    check([], stats)
    for k in range(3):
        items = [(s, t, d) for s in range(k) for t in range(s + 1, k + 1) for d in (1, 2)]
        for rows in [(), *((a,) for a in items), *product(items, repeat=2)]:
            for calls, threshold, shift in product((1, 2), range(4), range(2)):
                primes = scan(calls, threshold)[:calls]
                tags = primes + [0] * (calls - len(primes))
                # Keep the independent enumeration small, retaining whole batches.
                data = [expand(k, p, shift, rows) for p in tags]
                if any(k + len(w) + len(o) > 6 for w, o in data):
                    continue
                qs = [line(p, k, shift, rows) for p in tags]
                check(qs, stats, anchors=k)
                for q, (windows, leaves) in zip(qs, data):
                    _, ((_, matrix), _) = send(q)
                    assert edges(matrix) == numbered(k, windows, leaves)[1]
                if calls >= 2:
                    assert len(qs) == calls and k <= calls**2 + 1


def controls():
    stats = Counter()
    empty = line(2, 0, 0, [])
    two = line(3, 1, 0, [])
    six = line(2, 1, 0, [(0, 1, 1)] * 3)
    questions = [two, empty, two, six, (11, six[1])]
    mail = check(questions, stats, anchors=None)
    assert [bits for _, bits in mail] == [[0, 1], [1], [0, 1], [0, 1, 1], [0, 1, 1]]
    incoming = [bits for _, bits in mail]
    assert restore(questions, incoming[:-1]) == mail[:-1] + [(questions[-1], [])]
    assert restore(questions, incoming + [[0]]) == mail
    assert restore(questions, incoming[::-1]) != mail
    assert mail != mail[::-1] and mail != [m for i, m in enumerate(mail) if m not in mail[:i]]
    assert mail != [(q, bits[::-1]) for q, bits in mail]
    assert mail[-1] != mail[-2] and send(questions[-1])[1] == send(questions[-2])[1]
    # A single copy is a valid deletion here, but exact halving fails.
    p, (original, _, optimum) = two
    single = (p, (original, [1], optimum))
    assert check([single], stats)[0][1] == [0, 1]
    assert 2 * len(send(single)[1][1]) != 1
    # The supplied deletion is a witness. Removing that anchor before
    # counting changes the answer even if all induced comparisons survive.
    sample = line(3, 1, 1, [(0, 1, 2)])
    _, ((n, matrix), deleted) = send(sample)
    keep = [v for v in range(n) if v not in deleted]
    induced = [(x, y) for x, y in edges(matrix) if x in keep and y in keep]
    wrong = sum(all(w.index(x) < w.index(y) for x, y in induced) for w in permutations(keep))
    assert wrong == 2 and check([sample], stats)[0][1] == word(3)
    assert owners([0, 2, 1]) == [1, 0]
    assert word(0) == []
    assert restore([], [[1]]) == []
    return stats


def parameters():
    # Check doubled anchor lists directly, without materializing large graph matrices.
    trials = 0
    for weight, width in product(range(4), range(3)):
        r = weight + 1 + (2 * weight + 1)**width
        assert r == weight + (1 + (2 * weight + 1)**width) >= 2
        doubled = [2 * i + b for i in range(r*r + 1) for b in (0, 1)]
        assert owners(doubled) == list(range(r*r + 1))
        trials += 1
    return trials


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions for this replay')
    totals = Counter()
    batches(totals)
    assert all(totals[key] for key in ('duplicates', 'inner zeros', 'empty batches', 'empty orders'))
    print('generated interval batches', dict(sorted(totals.items())))
    print('order, tag, duplicate, endianness and single-copy controls', dict(sorted(controls().items())))
    print('formula parameter cases', parameters())
