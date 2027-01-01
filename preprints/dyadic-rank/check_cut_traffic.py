"""Check input and in-place CRT traffic. Run with python3 -B and assertions.

The price comparison adds numbering, input and CRT passes. The identical
replay on both sides includes its extra reads on literals. Bank views,
oracle comparisons and allocation are unmetered.
"""
from collections import Counter
from random import Random

from check_bias_readback import adc, flatten, locate
from check_controller import field_words, retreat, wide
from check_cut_chain import accepts, compile_chain
from check_cut_cover import blocks
from check_cut_dispatch import deliver
from check_cut_file import File, port
from check_cut_guard import Registers
from check_cut_number import Layout, number_code
from check_cut_odd import allowance, out_cost, screen
from check_cut_quotient import bipartite, reference
from check_cut_records import Slice, dirty, lower, rise
from check_cut_select import select
from check_cut_source import save, scan
from check_cut_synth import compile_pairs


def bank(offset, s, width, rng):
    end = offset+s*width
    return File(dirty(rng, end+17), offset, end.bit_length(), s, width)


def guards(file, before):
    assert before[:file.offset] == file.data[:file.offset]
    assert before[file.end:] == file.data[file.end:]


def reduce_word(b, q, h, word):
    magnitude, sign = divmod(word, 2)
    minus = retreat(b+1, q)
    assert minus == q-1 and magnitude < 1 << h
    _, times = field_words(b, q)
    return times(minus if sign else 1, h, magnitude), 4*(b+1)*h+(b+2)+(b+1)


def pack(rows, M, offset, rng):
    n, p, h = len(rows[0]), len(rows)-2, M.bit_length()
    s = n*(p+2)
    file = bank(offset, s, h+1, rng)
    before, fee = file.data[:], 0
    for j in range(s):
        ((kind, role), vertex), columns = locate(j, n, p)
        z = rows[role+(2 if kind == 'middle' else 0)][vertex]
        assert abs(z) <= M
        file.put(j, 2*abs(z)+int(z < 0))
        fee += columns+s.bit_length()+file.b+1
    guards(file, before)
    index = s.bit_length()*(n.bit_length()+1)+(p+2).bit_length()
    assert file.price()+fee == s*(out_cost(offset, s, h)+index)
    return file, file.price()+fee


def load(file, key, n, p, b, q):
    j, columns = flatten(key, n, p)
    before = file.price()
    z, cost = reduce_word(b, q, file.b-1, file.read(j))
    return z, cost+columns+file.price()-before


def census(rng):
    stats = Counter()
    for M in (*range(17), 31, 32, 255, 256):
        n, p = 2*M+1, 1
        rows = [list(range(-M, M+1))]*3
        file, price = pack(rows, M, rng.randrange(13), rng)
        image = file.data[:]
        for q in (2, 3, 17):
            b = (q-1).bit_length()
            for i, z in enumerate(sum(rows, [])):
                key, _ = locate(i, n, p)
                value, _ = load(file, key, n, p, b, q)
                assert value == z % q
                stats.update(tests=1, zero=z == 0, negative=z < 0, zero_width=M == 0)
        assert file.data == image and file.reads == 3*file.size
        stats.update(images=1, pack_price=price)
    print("Packed sign and magnitude", dict(stats))


def choose(raw, p, b):
    if accepts(list(map(set, raw))):
        return 'chain', compile_chain(raw, p, Counter())
    n, e = len(raw), sum(map(len, raw))
    cap = n+e+1
    mode, result = select(raw, p, cap, Counter())
    if mode != 'miss':
        return mode, result
    code, k, walks = compile_pairs(raw, p)
    quota, rate = allowance(n, e, 1, p, b)
    assert cap == quota < walks and k+1 <= len(code) <= quota*rate
    return 'walk', (code, k)


def write_numbered(source, layout, code):
    numbered, fee = number_code(layout, code)
    save(source, layout.a, numbered)
    return fee


def run(raw, rows, M, rng, stats, expected='chain'):
    n, p = len(raw), len(rows)-2
    s, radius = (p+2)*n, (n*M)**(p+2)
    total, grad, pins = reference(raw, rows, stats)
    qs, b, _ = screen((2*radius).bit_length())
    mode, (code, scratch) = choose(raw, p, b)
    assert mode == expected
    stats[mode] += 1
    t, k = len(qs), b*len(qs)+1
    layout = Layout(n, p, scratch)
    size, m, a = layout.size, len(code)+1, layout.a
    source = bank(0, m, 3+3*a, rng)
    numbering = 0 if mode == 'walk' else write_numbered(source, layout, code)
    image = source.data[:]
    frames = dirty(rng, m*(2+3*a+2*b)+13)
    data = dirty(rng, size*b+17)
    reg = Registers(data, 0, (size*b).bit_length(), size, b)
    inputs, pack_fee = pack(rows, M, 3, rng)
    frozen = inputs.data[:]
    slots = bank(7, s, k, rng)
    old = slots.data[:]
    slots.seed([0]*s)
    guards(slots, old)
    modulus, fee, openings = 1, slots.price(), 0
    r, u = s.bit_length(), (p+2).bit_length()
    address, index = u+2*r*u+r, r*(n.bit_length()+1)+u
    conversion = 4*(b+1)*M.bit_length()
    fetch = b+2+(b+1)+address+port(inputs.A, s, inputs.b)
    input_cost = t*s*(conversion+2*fetch)
    slot_port = port(slots.A, s, k)
    first, step = s*slot_port, s*(2*slot_port+2*r+2+index)
    assert fee == first
    keys = [((('end', i) if i < 2 else ('middle', i-2)), x)
            for i in range(2+p) for x in range(n)]
    transfer, product = a+b+1, 4*(b+1)*b
    point = conversion+2*transfer+product+port(reg.A, size, b)
    common = 8*(b+1)*k+2*b*product+2*k*(b+1)
    value = 4*(b+1)*k+4*(b+1)+2*product+2*k*b+k
    for count, q in enumerate(reversed(qs), 1):
        if mode == 'walk':
            numbering += write_numbered(source, layout, code)
            image = source.data[:]
        # Open and seed by rereading the actual input fields at this prime.
        frame = Slice(frames, 0, (m*(2+3*a+2*b)).bit_length(), m, a, b)
        stage, read = scan(source, frame, q)
        before = reg.price()+frame.price()
        for i in range(size):
            key, columns = layout.back(i)
            numbering += columns
            z, price = (0, 0) if key[0] == 'scratch' else load(inputs, key, n, p, b, q)
            reg.put(i, z)
            fee += price
        pos, up = rise(frame, q, reg, 0, m)
        assert pos+1 == m and reg.view()[s] == total % q
        for i in range(size):
            bit, columns = layout.hot(i)
            reg.put(i, bit)
            numbering += columns
        down = lower(frame, q, reg, pos, m+1)
        assert reg.view()[:s] == [z % q for z in grad]
        opening = stage+read+up+down+2*size*transfer+reg.price()+frame.price()-before
        openings += opening
        plus, times = field_words(b, q)
        shift, rem = times(1, k, radius), times(1, k, modulus)
        inv = 1
        for bit in reversed(range(b)):
            inv = times(times(inv, b, inv), b, rem if (q-2) >> bit & 1 else 1)
        assert inv*modulus % q == 1
        new = wide(k, modulus, b+1, q)
        fee += opening+2*4*(b+1)*k+2*b*product+2*k*(b+1)
        # Each step reads only one slot and updates that slot before advancing.
        for j in range(s):
            before = slots.price()+reg.price()
            x = slots.read(j)
            key, columns = locate(j, n, p)
            assert key == keys[j] and x == (pins[j]+radius) % modulus
            z, price = load(inputs, key, n, p, b, q)
            address_j, label_fee = layout.label(key)
            numbering += label_fee
            y = times(z, b, reg.read(address_j))
            assert y == pins[j] % q
            d = plus(plus(y, shift), times(times(1, k, x), b, q-1))
            digit = times(d, b, inv)
            updated, cells = adc(k, x, wide(k, modulus, b, digit))
            assert updated == (pins[j]+radius) % new
            slots.put(j, updated)
            fee += slots.price()+reg.price()-before+2*r+2+columns+price+2*transfer+product
            fee += 4*(b+1)*k+4*(b+1)+2*product+2*k*b+cells
        modulus = new
        assert source.data == image and inputs.data == frozen and inputs.reads == 2*count*s
        guards(slots, old)
        assert slots.view() == [(z+radius) % modulus for z in pins]
        bill = openings+count*(common+s*(point+value+conversion+2*fetch))
        assert fee == bill+first+count*step

    assert modulus > 2*radius and source.reads == t*m
    writes = t if mode == 'walk' else 1
    assert source.writes == writes*m
    label = address+a+1
    expected_numbering = writes*3*len(code)*label+t*(size*(5*a+3+index)+s*label)
    assert numbering == expected_numbering
    limit = layout.bound(len(code), t) if writes == 1 else t*layout.bound(len(code), 1)
    assert numbering <= limit
    observed, before = [], slots.price()
    for key in keys:
        j, columns = flatten(key, n, p)
        observed.append(slots.read(j))
        fee += columns
    fee += slots.price()-before
    assert observed == [z+radius for z in pins] and slots.reads == slots.writes == s*(t+1)
    guards(slots, old)
    delivery, credit = stats['delivery'], stats['credit']
    deliver(observed, pins, n, p, radius, k, 9, rng, stats)
    exit_price = s*(address+slot_port)
    premium, rebate = first+t*step+exit_price, s*k*(2+2*t)
    bus = t*(k+3*b+1)*max(0, s-1)
    shift_units = t*(14*b*t+4*b+6)+5*b+6
    retained = shift_units+k+2*t*k+bus
    original = shift_units+(s+1)*k+2*t*(s+1)*k+s*k+bus
    assert retained+rebate == original
    h = radius.bit_length()
    legacy = openings+t*common+s*(t*point+t*value+k)+original
    cost = fee+retained+stats['delivery']-delivery+numbering
    assert cost+stats['credit']-credit+rebate == (
        legacy+h+s*(out_cost(9, s, h)+index)+input_cost+premium+expected_numbering)
    stats.update(numbering=numbering, numbering_limit=limit, source_writes=writes)
    stats.update(hosts=1, primes=t, gates=t*len(code), input_reads=inputs.reads, pack=pack_fee,
                 input_extra=input_cost, updates=s*t, slot_reads=slots.reads,
                 slot_writes=slots.writes, premium=premium, rebate=rebate)


def main():
    rng, stats = Random(182960), Counter()
    census(rng)
    run([], [[] for _ in range(5)], 1, rng, stats)
    run([[]], [[1], [-1], [0]], 1, rng, stats)
    raw = [[2, 3, 5, 4, 3], [5, 4, 3, 2], [4, 3, 5], [5, 4], [5], []]
    rows = [[1, -1, 0, 1, 1, 1], [1, 0, 1, 1, 1, -1]]+[[1]*6]*3
    run(raw, rows, 1, rng, stats)
    rows = [[-2, 1, 2, 1, 1], [0, 1, 1, 1, 2], [0, 2, 1, 1, 1],
            [1, 1, 2, 1, 1], [1, 1, -1, -2, 1]]
    run([list(range(i+1, 5)) for i in range(5)], rows, 2, rng, stats)
    assert stats['negative'] and stats['cancelled'] and stats['queries'] == stats['pins']
    print("Two weight reads and in-place CRT through signed queries", dict(stats))
    stats.clear()
    exception = [list(range(i+1, 6)) for i in range(6)]
    exception[2].append(0)
    for raw, p, mode in ((bipartite([(2, 3)]), 3, 'original'),
                         (blocks([4]), 1, 'completed'), (exception, 3, 'walk')):
        rows = [[1]*len(raw) for _ in range(2+p)]
        rows[0][0] = -1
        run(raw, rows, 1, rng, stats, mode)
    assert stats['pins'] == stats['queries'] and stats['negative'] > 0
    print("Numbered quotient and walk programs through signed queries", dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
