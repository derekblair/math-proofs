"""One doubled port program for every collision word of a fixed graph.

Run python3 -B for the Python checks, --emit for the Lean driver, and
--verify FILE for its plain stdout. Lean receives raw rows, signed weights,
an anchor, arity, moduli and widths. Compare every grouped reply and its
pullback, the final bank including restored links, and the combined pins.
Compare the entire bank again after depositing unscaled gradients.
"""
import argparse
import json
from collections import Counter
from math import factorial, prod
from pathlib import Path

from check_cut_bit_compiler import masses
from check_cut_bit_packed import reference
from check_cut_bit_rounds import partitions
from check_cut_quotient import reference as injection


def cases():
    yield 1, 0, [[]], [1, -1, 0]
    yield 2, 1, [[1, 1], [0]], [1, -1]*4
    yield 1, 2, [[2, 1, 2], [2], [0, 1]], [1, -1, 0, 1, -2, 2, 0, -1, 1]
    yield 3, 1, [[1, 2], [2, 0], [0, 1]], [1]*15
    for a in (0, 3):
        yield 2, a, [[2, 3, 2], [], [1, 1, 3], [1, 0]], [
            -1, 1, 2, 0, 0, 1, -1, 1, -2, 1, 0, 1, 1, 1, 2, -1]
    # Dense, with rank one on every nonempty sibling panel.
    yield 3, 4, [[y for y in range(5) if y != x] for x in range(5)], [
        -1, 1, 2, 0, 1, 2, -1, 1, 1, 1, -1, 0, 1, -1, 1,
        1, -1, 1, 2, -1, 2, 1, 0, 1, -1]
    yield 4, 2, [[2, 4, 2, 5, 3, 4], [], [1], [1, 1], [1], [1]], [
        1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -2, 1, 1,
        0, 0, 1, 1, 1, 0, 0, 0, 2, 0, -1, 1, 0, 0, 1, 1, 1, 1]


def work(rows):
    """Keep the last occurrence of each target and each bucket key."""
    ordered = [list(reversed(dict.fromkeys(reversed(row)))) for row in rows]
    for x, row in enumerate(ordered):
        buckets = {}
        for z in reversed(row):
            for y in reversed(ordered[z]):
                if y != x:
                    buckets.setdefault(y, []).append(z)
        for y, mids in reversed(buckets.items()):
            assert set(mids) == {v for v in rows[x] if y in rows[v]}
            yield x, y, mids[::-1]


def program(p, a, n, pairs):
    """Emit in execution order, keeping a stack for each right fold."""
    ops = []
    base = 1+4*n*(p+2)

    def port(j, x):
        return 1+2*(j*2*n+x)

    def gate(mul, x, y):
        j = base+6*len(ops)+4
        assert all(0 < v < j-4 for v in (x, y))
        ops.append((j, x, y, mul))
        return j

    terms = []
    for x, y, mids in pairs:
        factors = []
        for r in range(2, p+2):
            s = port(r, n+a)
            for z in reversed(mids):
                s = gate(False, port(r, z), s)
            factors.append(s)
        s = gate(True, port(0, x), port(1, y))
        for f in reversed(factors):
            s = gate(True, f, s)
        terms.append(s)
    out = port(0, n+a)
    for t in reversed(terms):
        out = gate(False, t, out)
    assert len(ops) == p*sum(len(zs) for _, _, zs in pairs)+(p+2)*len(pairs)
    return base+6*len(ops), out, ops


def plans():
    for p, a, rows, weights in cases():
        n = len(rows)
        assert 0 <= a < n and len(weights) == n*(p+2)
        assert all(y in range(n) and x != y for x, row in enumerate(rows) for y in row)
        pairs = list(work(rows))
        end, out, ops = program(p, a, n, pairs)
        radius = (n*max(map(abs, weights)))**(p+2)
        runs = []
        modulus = 1
        for q in (2, 3, 5, 7, 11, 13, 17, 19, 23):
            runs.append((q, max(q, end).bit_length()))
            modulus *= q
            if q >= 5 and modulus > 2*radius:
                break
        assert modulus > 2*radius
        yield (p, a, rows, weights, runs), (end, out, ops), pairs


def emit():
    print('''import MathProofs.DyadicRank.StoredBodyPrice
open DyadicRank StoredBit StoredLift

def checkBody (samples : List (ℕ × ℕ × List (List ℕ) × List ℤ × List (ℕ × ℕ))) :
    IO Unit := do
  for (p,a,raw,ws,runs) in samples do
    let n := raw.length
    if ha : a < n then
      let N : StoredWalk.Graph n := fun i =>
        raw[i.val]!.map fun x => ⟨x % n, Nat.mod_lt x (Nat.zero_lt_of_lt ha)⟩
      let z : Pattern.Weight p n := fun j => ws[number j.1*n+j.2.val]!
      let roles : List (Pattern.Role p) :=
        none :: some none :: (List.finRange p).map Pattern.mid
      let sites : List (Request p n) :=
        none :: roles.flatMap fun r => (List.finRange n).map fun x => some (r,x)
      for (q,w) in runs do
        let c := StoredBody.program q p N ⟨a,ha⟩
        let v := weights q z
        let readAll := fun (reply : ZMod q × Updates q) =>
          sites.map fun j => (observe v reply j).val
        let stop := StoredBit.Stream.cursor (c.body ++ blank c)
        let b := Array.replicate (stop*w+3) (Arena.narrow 1 1)
        let t := StoredReuse.Machine.run (schedule c v) b w
        IO.println [q,c.out,c.body.length,stop,t.moves]
        for (u,s,g) in (partitions p).zip t.answers do
          IO.println (s.val :: g.map ZMod.val)
          IO.println (readAll (s,distribute n u v (requests c) g))
        IO.println (t.bank.toList.map Fin.val)
        IO.println (readAll (execute c v b w))
        let y := combine c v (partitions p) t.answers
        let deposited := StoredBody.pack w p n y t.bank
        IO.println [y.2.length,deposited.2,StoredBody.bill p N,StoredBody.service p N]
        IO.println (deposited.1.toList.map Fin.val)
    else
      throw (IO.userError "anchor out of range")

#eval checkBody [''')
    print(',\n'.join('  '+str(data) for data, _, _ in plans())+']')


def reply(bank, ops, out, word, a, n, weights, q, stats):
    """Evaluate and differentiate, then mark each site without division."""
    blocks = [[0], [1]]+[[i+2 for i, b in enumerate(word) if b == j]
                        for j in range(max(word)+1)]
    p = len(word)
    for r in range(p+2):
        for x in range(2*n):
            j = 1+2*(r*2*n+x)
            if r >= len(blocks):
                z = int(x == n+a)
            elif x < n:
                z = prod(weights[i*n+x] for i in blocks[r])
            else:
                z = 0
            bank[j:j+2] = [z % q, 0]
    for j, x, y, mul in ops:
        bank[j-4:j+2] = [j+6 if j != out else 0, x, y, q if mul else 1,
                         (bank[x]*bank[y] if mul else bank[x]+bank[y]) % q, 0]
    bank[out+1] = 1
    for j, x, y, mul in reversed(ops):
        for u, v in ((x, y), (y, x)):
            bank[u+1] = (bank[u+1]+bank[j+1]*(bank[v] if mul else 1)) % q
    grads = []
    unscaled = [0]*len(weights)
    marked = [bank[out]]+[0]*len(weights)
    for r in range(p+2):
        for x in range(n):
            j = 1+2*(r*2*n+x)
            g = bank[j+1]
            grads.append(g)
            if r < len(blocks):
                for i in blocks[r]:
                    marked[1+i*n+x] = g*bank[j] % q
                    other = prod(weights[t*n+x] for t in blocks[r] if t != i)
                    unscaled[i*n+x] = g*other % q
                stats['live_zero'] += int(g and bank[j] == 0)
            else:
                stats['live_vacant'] += int(g != 0)
    mu = prod((-1)**(len(b)-1)*factorial(len(b)-1) for b in blocks)
    return [bank[out]]+grads[::-1], marked, unscaled, mu


def check(lines=None):
    stats = Counter()

    def compare(values):
        if lines is not None:
            assert json.loads(next(lines)) == values, (stats['cases'], stats['rounds'])

    for (p, a, rows, weights, runs), (end, out, ops), pairs in plans():
        n, words = len(rows), partitions(p)
        grouped = masses(rows, p, weights, words)
        signed = reference(rows, weights, p)
        matrix = [weights[i:i+n] for i in range(0, len(weights), n)]
        total, gradients, pins = injection(rows, matrix, Counter())
        assert signed == [total]+pins
        recovered = [0]*len(signed)
        modulus = 1
        mul = sum(m for _, _, _, m in ops)
        assert mul == (p+1)*len(pairs)
        moves = len(words)*(19*len(ops)+2*mul+2+5*len(weights))
        stats.update(cases=1, pairs=len(pairs), useful=sum(len(z) for _, _, z in pairs),
                     repeats=sum(len(r)-len(set(r)) for r in rows))
        for q, w in runs:
            compare([q, out, len(ops), end, moves])
            bank = [(1 << w)-1]*end
            combined = [0]*len(signed)
            packed = [0]*len(weights)
            for word in words:
                answers, marked, unscaled, mu = reply(bank, ops, out, word, a, n, weights, q, stats)
                compare(answers)
                assert marked == [v % q for v in grouped[word]]
                compare(marked)
                combined = [(v+mu*z) % q for v, z in zip(combined, marked, strict=True)]
                packed = [(v+mu*z) % q for v, z in zip(packed, unscaled, strict=True)]
                stats.update(calls=1, adjoints=len(weights), zero_mu=(mu % q == 0))
            assert len(bank) == end and all(0 <= v < 1 << w for v in bank)
            bits = [v >> i & 1 for v in bank for i in range(w)]+[1]*3
            compare(bits)
            compare(combined)
            assert combined == [v % q for v in signed]
            assert packed == [g % q for g in gradients]
            assert combined[1:] == [g*x % q for g, x in zip(packed, weights, strict=True)]
            updates = len(words)*len(weights)
            copies = len(signed)+2*updates
            bill = 4*len(ops)+moves+copies
            service = bill+6*len(words)*len(ops)
            compare([updates, copies, bill, service])
            bank[:len(signed)] = [combined[0]]+packed
            after = [v >> i & 1 for v in bank for i in range(w)]+[1]*3
            assert after[len(signed)*w:] == bits[len(signed)*w:]
            compare(after)
            live = sum(g != 0 and x == 0 for g, x in zip(packed, weights, strict=True))
            stats.update(dense=len(packed), deposits=updates, copies=copies, packed_bits=len(after),
                         live_deposit=live, bill=bill, service=service)
            for i, z in enumerate(combined):
                recovered[i] += modulus*((z-recovered[i])*pow(modulus, -1, q) % q)
            modulus *= q
            charge = 4*len(ops)+moves+6*len(words)*len(ops)
            assert service == charge+copies <= (1+6*factorial(p))*end+copies
            stats.update(rounds=1, records=len(ops), played=len(words)*len(ops),
                         charge=charge, moves=moves, final_bits=len(bits))
        assert [z if 2*z < modulus else z-modulus for z in recovered] == signed
        stats.update(pins=len(weights), negative=sum(z < 0 for z in signed[1:]))
    assert all(stats[k] for k in ('negative', 'live_zero', 'live_vacant', 'zero_mu', 'live_deposit'))
    if lines is not None:
        assert next(lines, None) is None
    print('body comparison' if lines is not None else 'body Python', dict(sorted(stats.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', action='store_true')
    mode.add_argument('--verify', type=Path)
    args = parser.parse_args()
    if args.emit:
        emit()
    elif args.verify:
        with args.verify.open() as lines:
            check(lines)
    else:
        check()
