"""Check the six incoming channels of the ribbon session.

Run the actual frame scanner on short words. For large programs stream
logical accesses with unary lengths, without expanding the quadratic
command tape. The named reader, handoff, selector and interpreter are shared.
"""
from collections import Counter, deque
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations_with_replacement, product
from pathlib import Path


spec = spec_from_file_location("frame", Path(__file__).with_name("urm-frame-audit.py"))
frame = module_from_spec(spec)
spec.loader.exec_module(frame)
allocation, handoff, ribbon = map(frame.audit, ("allocation", "handoff", "ribbon"))
producer = allocation.producer
link, gate = producer.link, producer.gate


def stream(bits):
    """Replay both bursts directly, recording each address as a length."""
    memory, old = bytearray(), deque()
    work, code, scan = 3, 0, 2
    for i, bit in enumerate(bits):
        memory.append(0)
        work += 9*i+22
        old.append(memory[i])
        memory[i] = bit
        code += i+3
        scan += 13*i+18
    for i in range(len(bits)):
        old.append(memory[i])
        code += i+3
        scan += 13*i+18
    work += 5*code+scan+2*(len(bits)+code)+5*len(old)+2*(len(memory)+len(old))
    for _ in bits:
        assert old.popleft() == 0
        work += 5
    assert code == len(bits)*(len(bits)+5)
    return bytes(memory), bytes(old), work+1


def channel(xs, bus, totals):
    t = ribbon.serial.Tapes()
    bits = bytes(t.supply(xs) if bus else xs)
    n = len(bits)
    spare, result, work = stream(bits)
    if n <= 96:
        assert frame.transfer(bits) == (spare, result, work)
        totals["scanner"] += 1
    assert spare == result == bytes(xs)
    release = deque(spare)
    t.drop(release)
    assert not release
    out = t.deliver(deque(result)) if bus else list(result)
    cost = work+t.extra
    assert out == list(xs) and cost == 49*(n*(n-1)//2)+126*n+7+4*n*bus
    totals.update(channels=1, buses=bus, accesses=2*n, released=n, work=cost)
    return out


def named(edges, bags, reject, B, totals):
    m = len(edges)
    q = max((x for bag in bags for x in bag), default=-1)+1
    v, s = max(1, q.bit_length()), B+max(1, m.bit_length())+1
    tree = link.radix.normalize(q, edges, bags, [None]+[0]*(len(bags)-1))
    b, depth = max(1, max(len(node.bag) for node in tree)), len(tree)
    prefix = allocation.named(tree, v, depth-1)
    pairs = list(combinations_with_replacement(range(q), 2))
    first = edges[0] if m else None
    dense = bytes(bit for e in pairs for bit in
                  (int(reject and e == (0, 0)), 1, *gate.wires(s, 1 << (s-1)),
                   int(e == first), int(m < 2 or e != edges[-1])))
    outline, rest, _ = allocation.translate(prefix+dense, v, b, depth)
    node, raw, data, tail = producer.read(outline+rest, q, b, v, s, depth)
    assert not tail and rest == dense
    _, guarded, force, permit = producer.layout.layout(q, raw, m, s, data, 1, Counter())
    tape, _ = producer.produce(node, b, v, s, m, Counter())
    parsed, _, suffix = link.parse(tape, depth, b, v, s, m)
    assert not suffix
    width = (3*depth).bit_length()+producer.layout.attempt_bits(b)
    writer = link.Writer(sorted(edges), s, v, width, Counter())
    handoff.assemble(link, writer, b, producer.normalize_script(parsed, b), Counter())
    selector = [int(j == min(m, 1)) for j in range(m+1)]
    channels = ribbon.marks(B), writer.tape, guarded, force, permit, selector
    before = totals["work"]
    bs, code, xs, lo, hi, k = (channel(x, j >= 3, totals) for j, x in enumerate(channels))
    R, g = len(prefix+dense)+B+2, len(pairs)-m
    # Use just the program and guard term already covered by either invoice.
    Z, price = len(code)+g, totals["work"]-before
    u = R+Z
    assert len(xs) == g+m*(s+2) and m*(s+2)+1 <= R
    assert max(map(len, channels)) <= u
    assert price <= 150*u*u+768*u+42
    assert price+Z <= 21*53*u*u+5
    totals.update(sessions=1, rejected=reject, program=len(code), bound=150*u*u+768*u+42)
    (bad, bank, required, ns, ms, _, _), *_ = ribbon.inspect(bytearray(bs), lo, xs)
    assert bad == reject and bank == guarded[g:] and required == force
    if not bad:
        clock, pending, restored, _, _ = ribbon.extent.measure(ns, ms, code)
        assert not pending and len(clock) == len(writer.events)
        evaluator = ribbon.seq.Interpreter(m, s, list(reversed(restored)), len(clock), Counter())
        root = evaluator.run(bank, 1)
        probe = evaluator.run(ribbon.index.changed(s, bank, required, hi, Counter()), 1)
        assert gate.value(ribbon.index.checked_scalar(root[1:s+1], k, probe, Counter())) == 1
        totals["accepted"] += 1


if __name__ == "__main__":
    small = Counter()
    for d in range(9):
        for word in product((0, 1), repeat=d):
            for ports in (False, True):
                channel(word, ports, small)
    print("All tape and bus words through eight bits", small)
    stats = Counter()
    for edges, bags in (([], [()]), ([], [(0,)]), ([(0, 1)], [(0, 1)]),
                        ([(0, 1), (2, 3)], [(), (0, 1), (2, 3)]),
                        ([(0, 1), (0, 2), (1, 2)], [range(3)])):
        for B, bad in product((0, 3), (False, True) if bags[0] or edges else (False,)):
            named(edges, bags, bad, B, stats)
    assert stats["channels"] == 6*stats["sessions"] == 108
    assert stats["accepted"] == 10 and stats["rejected"] == 8
    print("Named delivery with logical replay above 96 bits", stats)
