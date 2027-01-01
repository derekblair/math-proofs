"""Run the signed bit-file driver from immutable input to the compact CRT bank.

Use python3 -B for the Python checks, --emit for the Lean driver, and
--verify FILE for its plain stdout. The Lean runner receives only input
dimensions, the bit string, extra scratch length and requested anchors.
"""
import argparse
import json
from collections import Counter
from math import prod
from pathlib import Path

from check_cut_bank_acquire import encode
from check_cut_bank_body import cases, program, reply, work
from check_cut_bit_packed import reference
from check_cut_bit_pins import formula
from check_cut_bit_rounds import odd_primes, partitions


def samples():
    yield 3, 1, [], [], []
    # Two long runs with identical middle lists within each side.
    yield 2, 1, [[3, 4, 5]]*3+[[0, 1, 2]]*3, [1]*24, [0]
    yield 2, 0, [[2, 1, 2], [2], []], [0]*12, [0]
    yield 1, 1, [[1], [2], []], [-1, 0, 0, 0, 0, -1, 0, 1, 0], [0]
    for p, a, rows, weights in cases():
        if len(rows) <= 2:
            yield p, 1, rows, weights, [0]
        elif len(rows) == 3 and p == 1:
            yield p, 2, rows, weights, [0, a]
        elif len(rows) == 4 and a == 0:
            yield p, 2, rows, weights, [0]


def files():
    for i, (p, limit, rows, weights, anchors) in enumerate(samples()):
        n = len(rows)
        pairs = [(x, y) for x, row in enumerate(rows) for y in row]
        for j in range(n):
            pairs.insert(2*j, (n, n-1-j))
        data = encode(n, limit, weights, pairs)
        yield (p, n, limit, i+3, data, anchors), rows, weights


def emit():
    print('''import MathProofs.DyadicRank.StoredBodyFile
import MathProofs.DyadicRank.StoredBodySharedFrame
import MathProofs.DyadicRank.StoredBodySeries
open DyadicRank StoredBit StoredWalk

def checkFrame (p n M extra : ℕ) (file : String) (anchors : List ℕ) : IO Unit := do
  let u := (file.toList.map fun c => Arena.narrow 1 (if c = '1' then 1 else 0)).toArray
  let s := File.shape p n M u
  let b := Array.replicate (Bucket.span s + extra) (Arena.narrow 1 1)
  IO.println [u.size,File.front p n M,File.stride n,File.pairs p n M u,
    s.n,s.e,s.M,s.p,s.radius,s.count,s.limit,s.digits]
  IO.println s.screened
  let roles : List (Pattern.Role p) := none :: some none :: (List.finRange p).map Pattern.mid
  IO.println (roles.flatMap fun r => (List.finRange n).map fun x => File.weight M u (r,x))
  let t := Bucket.ingest p n M u b
  let r := Bucket.rows p n M u b
  let W := Stamp.measure r.1
  IO.println [Bucket.width s,Bucket.span s,t.used,t.reads,t.writes,t.probes,r.2,
    r.1.reads,r.1.writes,W.1,W.2,Bucket.probes p n M u b,Bucket.work p n M u b]
  IO.println (t.heap.toList.map Fin.val)
  IO.println r.1.starts.toList
  IO.println (r.1.data.toList.map Fin.val)
  IO.println [StoredBody.capacity p n W.1,StoredBody.bits s W.1,
    (StoredBody.allocate s W.1).size,StoredBody.wide s]
  if n = 0 then IO.println [StoredBody.Input.solve p n M u none]
  for j in anchors do
    if ha : j < n then
      let gen := StoredBody.generate p (Stamp.recover r.1) ⟨j,ha⟩
      let f := StoredBody.Input.run p n M u b ⟨j,ha⟩
      IO.println [j,gen.1.length,gen.2,f.modulus,f.columns,f.accesses,f.bank.size]
      IO.println (f.bank.toList.map Fin.val)
      let readings := (List.range f.bank.size).map (Pins.read s.radius f)
      IO.println (readings.map Prod.fst)
      IO.println (readings.map Prod.snd)
      let G := Stamp.recover r.1
      let a : Fin n := ⟨j,ha⟩
      let carried := StoredBody.Input.staged p n M u b a
      IO.println [carried.transfers,carried.bank.size,carried.result.modulus,
        carried.result.columns,carried.result.accesses]
      IO.println (carried.result.bank.toList.map Fin.val)
      let short := StoredBody.Runs.shared s G a (File.weight M u)
      IO.println [(StoredBody.Runs.emitBody p G a).1.length,
        StoredBody.Runs.savings p (work G), StoredBody.Runs.span s G a,
        StoredBody.Runs.word s G a, (StoredBody.Runs.bank s G a).size]
      IO.println (short.bank.toList.map Fin.val)
      IO.println ((List.range short.bank.size).map fun i => (Pins.read s.radius short i).1)
    else
      throw (IO.userError "invalid anchor")
''')
    for (p, n, limit, extra, data, anchors), _, _ in files():
        print(f'#eval checkFrame {p} {n} {limit} {extra} "{"".join(map(str, data))}" {anchors}')


def decode(data, n, p, limit):
    """Check the field widths, interleaved permutation and original target order."""
    def take(start, length):
        assert start+length <= len(data)
        return sum(data[start+j] << j for j in range(length))

    h, d = limit.bit_length()+1, n.bit_length()
    front = (p+2)*n*h
    codes = [take(i, h) for i in range(0, front, h)]
    weights = [(-1)**(x % 2)*(x//2) for x in codes]
    assert all(abs(x) <= limit for x in weights)
    stride = max(1, 2*d)
    assert (len(data)-front) % stride == 0
    rows = [[] for _ in range(n)]
    order, arcs = [], []
    for i in range(front, len(data), stride):
        x, y = take(i, d), take(i+d, d)
        assert x <= n and y < n and x != y
        if x == n:
            order.append(y)
        else:
            rows[x].append(y)
            arcs.append((x, y))
    assert order == list(reversed(range(n)))
    return rows, weights, arcs, front, stride


def compact(n, arcs, extra, rows):
    """Rebuild head pointers and compare the chains against the raw rows."""
    heads, links = [0]*n, []
    for x, y in arcs:
        links.append((y, heads[x]))
        heads[x] = len(links)
    words = heads+[v for pair in links for v in pair]
    width = (n+len(arcs)).bit_length()
    dirty = [v >> i & 1 for v in words for i in range(width)]+[1]*extra
    starts, targets = [0], []
    for x, j in enumerate(heads):
        values = []
        while j:
            y, j = links[j-1]
            values.append(y)
        assert values == rows[x][::-1]
        targets.extend(dict.fromkeys(values))
        starts.append(len(targets))
    return dirty, starts, targets


def frame(rows, p, a, ws, qs, w, capacity, radius):
    """Restore the joint biased integers from packed gradient residues."""
    pairs = list(work(rows))
    end, out, ops = program(p, a, len(rows), pairs)
    assert end <= capacity < 1 << w
    bank = [0]*capacity
    values = [0]*(1+len(ws))
    modulus = 1
    for q in reversed(qs):
        assert q < 1 << w
        sums = [0]*len(values)
        for word in partitions(p):
            ans, _, grads, mu = reply(bank, ops, out, word, a, len(rows), ws, q, Counter())
            for i, z in enumerate([ans[0]]+grads):
                sums[i] = (sums[i]+mu*z) % q
        bank[:len(sums)] = sums
        for i, factor in enumerate([1]+ws):
            residue = bank[i]*factor % q
            digit = (residue+radius-values[i])*pow(modulus, -1, q) % q
            values[i] += modulus*digit
        modulus *= q
        assert all(0 <= z < modulus for z in values)
    return len(ops), out, values


def check(lines=None):
    stats = Counter()

    def compare(values):
        if lines is not None:
            actual = json.loads(next(lines))
            assert actual == values, (stats['files'], actual, values)

    for (p, n, limit, extra, data, anchors), original, weights in files():
        rows, ws, arcs, front, stride = decode(data, n, p, limit)
        assert (rows, ws) == (original, weights)
        e, m = len(arcs), 1+len(ws)
        radius = (n*limit)**(p+2)
        count = (2*radius).bit_length()
        ceiling = 8*(count+2)*((count+1).bit_length()+1)
        digits = ceiling.bit_length()
        qs = odd_primes(ceiling, count)
        compare([len(data), front, stride, n+e, n, e, limit, p, radius, count, ceiling, digits])
        compare(qs)
        compare(ws)
        heap, starts, targets = compact(n, arcs, extra, rows)
        d, width = len(targets), (n+e).bit_length()
        walks = sum(len(set(rows[y])) for row in rows for y in set(row))
        probes = (n+e)*2*n.bit_length()
        cost = probes+(2*n+6*e)*width
        transfers = 4*n+7*e+1+5*d
        compare([width, (n+2*e)*width, e, e, n+3*e, probes, n+2*e,
                 n+3*e, 2*n+1+2*d, walks, 3*d, cost, transfers])
        compare(heap)
        compare(starts)
        compare(targets)
        capacity = 1+4*len(ws)+6*(2*p+2)*walks
        w, k = max(digits, capacity.bit_length()), digits*count+1
        compare([capacity, w, capacity*w, k])
        signed = reference(rows, ws, p)
        assert all(abs(x) <= radius for x in signed)
        assert 2*radius < prod(qs) < 1 << k
        stats.update(files=1, input_bits=len(data), arcs=e, repeats=e-d, walks=walks,
                     guard_bits=extra, probes=cost, transfers=transfers)
        if n == 0:
            assert signed == [0] and not anchors
            compare(signed)
            continue
        assert anchors[0] == 0
        for a in anchors:
            length, out, values = frame(rows, p, a, ws, qs, w, capacity, radius)
            columns, accesses = formula(digits, k, count, m)
            compare([a, length, out, prod(qs), columns-m*k, accesses-m, m])
            assert values == [radius+v for v in signed]
            compare(values)
            compare(signed)
            compare([k]*m)
            keys = [zs for _, _, zs in work(rows)]
            words = len(partitions(p))
            muls = (p+1)*len(keys)
            bill = (4*length+words*(19*length+2*muls+2+5*(m-1))
                    + m+2*words*(m-1))
            compare([count*bill, capacity*w, prod(qs), columns-m*k, accesses-m])
            compare(values)
            stats.update(bank_moves=count*bill)
            saved = sum(p*(1+len(x)) for x, y in zip(keys, keys[1:]) if x == y)
            merged = [x for i, x in enumerate(keys) if not i or keys[i-1] != x]
            short = 2*len(keys)+p*sum(1+len(x) for x in merged)
            assert short+saved == length
            span = 1+4*len(ws)+6*short
            word = max(digits, span.bit_length())
            assert span*word <= capacity*w
            compare([short, saved, span, word, span*word])
            compare(values)
            compare(signed)
            stats.update(records=length, saved=saved, shared=short, runs=len(merged),
                         pairs=len(keys), packed=span*word, surveyed=capacity*w)
            stats.update(frames=1, primes=count, pins=m-1, zero_limit=(limit == 0),
                         negative=sum(v < 0 for v in signed[1:]),
                         positive=sum(v > 0 for v in signed[1:]), columns=columns-m*k,
                         accesses=accesses-m, read_columns=m*k, read_accesses=m)
    assert all(stats[k] for k in ('negative', 'positive', 'repeats', 'zero_limit', 'saved'))
    if lines is not None:
        assert next(lines, None) is None
    print('frame comparison' if lines is not None else 'frame Python', dict(sorted(stats.items())))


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
