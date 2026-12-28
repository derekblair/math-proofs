"""Run the walk branch through the two banks, shifted CRT and site queries.

Use python3 -B with assertions. Sizes in the bounds use the full allowance.
Only the accessed prefixes and guards are allocated. The reference answers
come from permutations, independently of all residues and of the compiler.
"""
from collections import Counter
from random import Random

from check_archive import c
from check_bias_readback import adc, flatten, invert, locate
from check_cut_file import File, execute, port
from check_cut_load import rational
from check_cut_odd import allowance, out_cost, screen
from check_cut_records import Slice, dirty
from check_cut_synth import compile_pairs, factor
from check_stored_jet import cuts, literal


def deliver(slots, pins, n, p, radius, wide, offset, rng, stats):
    """Only the oracle comparison at readback uses the literal answers."""
    s = (2+p)*n
    mask, h = invert(radius)
    width = h+1
    end = offset+s*width
    data = dirty(rng, end+17)
    before = data[:]
    out = File(data, offset, end.bit_length(), s, width)
    index = decode = 0
    keys = []
    for i in range(s):
        key, columns = locate(i, n, p)
        keys.append(key)
        index += columns
        (kind, role), vertex = key
        slot = (role + (2 if kind == "middle" else 0))*n + vertex
        assert slot == i
        word, columns = adc(width, slots[slot], mask, 1)
        decode += columns
        out.put(i, word)
    assert before[:offset] == data[:offset] and before[end:] == data[end:]
    cost = out.price()+index+decode+h+s*(s.bit_length()+width+1)
    J = s.bit_length()*(n.bit_length()+1)+(2+p).bit_length()
    assert index == s*J and width <= wide
    credit = s*(wide-width)
    assert cost+credit == h+s*(wide+out_cost(offset, s, h)+J)
    opened = out.price()
    rng.shuffle(keys)
    seen, labels = set(), 0
    for key in keys:
        i, columns = flatten(key, n, p)
        labels += columns
        seen.add(i)
        assert out.read(i)-(1 << h) == pins[i]
    assert seen == set(range(s))
    r, u = s.bit_length(), (2+p).bit_length()
    query = u+2*r*u+r+port(out.A, s, width)
    assert labels+out.price()-opened == s*query
    stats.update(delivery=cost, credit=credit, queries=s, read_charge=s*query)


def run(raw, p, offset, rng, stats):
    n, M, e = len(raw), 2, sum(map(len, raw))
    s, radius = n*(2+p), (n*M)**(2+p)
    rows = [[rng.randint(-M, M) for _ in raw] for _ in range(2+p)]
    total, pins = literal(raw, rows, stats)
    qs, b, _ = screen((2*radius).bit_length())
    rank = max([1]+[len(rational(raw, a, z)[1]) for a, z in cuts(tuple(range(n)))])
    Q, C = allowance(n, e, rank, p, b)
    L = Q*C
    code, k, W = compile_pairs(raw, p)
    size = s+k+1
    assert k+1 <= len(code) <= L
    # One extra instruction for each input copy. It is the only operation
    # whose second operand is a site in the emitted walk program.
    nodes = len(code)-sum(op == 'mul' and v < s for op, _, _, v in code)
    d = c(n)
    survey = ((n+e)*(3*(d+1)+1)+n*(d+2)+1+n*(d+6)+e*(d+4)
              +W*(4*(d+1)+8+2*(d+1)+p+6))
    prepare = survey+3*nodes+2*len(code)+1
    G = 15*d+41+p+5*(1+2*(factor(p, 2)+7))+1
    assert prepare <= max(Q, W)*G
    A = ((s+L)*b).bit_length()
    B = ((L+1)*(2+3*c(s+L)+2*b)).bit_length()
    registers = dirty(rng, size*b+13)
    frames = dirty(rng, (len(code)+1)*(2+3*c(size)+2*b)+19)
    slots, modulus, charged = [0]*s, 1, 0
    for q in reversed(qs):
        file = File(registers, 0, A, size, b)
        records = Slice(frames, 0, B, len(code)+1, c(size), b)
        inputs = [v % q for row in rows for v in row]+[0]*(k+1)
        primal, _ = execute(records, file, q, code, inputs, s, stats)
        assert primal[s] == total % q
        inverse = pow(modulus, -1, q)
        for i in range(s):
            residue = inputs[i]*file.read(i) % q
            slots[i] += modulus*((residue+radius-slots[i])*inverse % q)
        modulus *= q
        charged += file.price()
    assert 2*radius < modulus < 1 << (b*len(qs)+1)
    assert charged <= len(qs)*(15+11*L+3*s)*port(A, s+L, b)
    deliver(slots, pins, n, p, radius, b*len(qs)+1, offset, rng, stats)
    stats.update(hosts=1, fit_above_quota=W > Q, setup_bound=prepare, file_charge=charged)
    print("n, p, rank, walks, quota, length, primes", (n, p, rank, W, Q, len(code), len(qs)))


def main():
    rng, stats = Random(18294), Counter()
    run([], 3, 0, rng, stats)
    run([[]], 3, 1, rng, stats)
    run([[4, 1, 3, 1, 2], [5], [5, 5], [5], [5], []], 4, 13, rng, stats)
    complete = [[v for v in range(5) if v != x] for x in range(5)]
    for row in complete:
        row.append(row[0])
        rng.shuffle(row)
    run(complete, 3, 17, rng, stats)
    assert stats["fit_above_quota"] and stats["negative"] and stats["zero_weights"]
    print("Walk dispatch through addressed replies", dict(stats))


if __name__ == "__main__":
    main()
