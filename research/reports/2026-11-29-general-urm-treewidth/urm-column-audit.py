"""Emit raw packet fixtures or audit their Lean groupings and slot scripts.

Run without arguments for binary strings, one per line. Pass the Lean
JSONL output as the only argument to check fields, widths and postorder.
Some cases test framing and grouping outside the simple-graph promise.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys


groups = run_path(str(Path(__file__).with_name("urm-group-audit.py")))
separator = groups["separator"]


def cases():
    # Empty and padded headers. A single sign bit represents either -1 or 0.
    yield 0, 0, [], ""
    yield 19, 7, [], "000"
    for required, allowed, weight in product((0, 1), (0, 1), (-1, 0)):
        yield 0, 0, [(0, 0, required, allowed, weight)], "01100"
    # Preserve identical rows, repeated endpoints with unequal payloads,
    # both orientations, and a loop in the same nontrivial grouping.
    yield 5, 3, [
        (3, 1, 0, 1, -8), (1, 3, 1, 0, 7), (3, 1, 0, 1, -8),
        (3, 1, 1, 1, 0), (4, 4, 0, 0, -1), (4, 3, 1, 0, 2),
        (5, 0, 1, 1, -3), (0, 1, 0, 1, 3),
    ], "111001"
    yield 257, 129, [
        (2**257-1, 0, 1, 1, -2**129), (2**256+1, 2**257-1, 0, 1, 2**129-1),
    ], "1" * 73
    # All labelled five-vertex graphs and five sparse-label instances.
    for i, edges in enumerate(groups["cases"]()):
        p = max((v.bit_length() for edge in edges for v in edge), default=0) + i % 3
        w = i % 9
        weights = (-2**w, -1, 0, 2**w-1)
        rows = [(u, v, (i+j) % 2, (i+j)//2 % 2, weights[(i+3*j) % 4])
                for j, (u, v) in enumerate(edges)]
        yield p, w, rows, ("", "0", "10011", "00010111")[i % 4]


def wire(p, w, rows, suffix):
    def bits(x, width):
        return "".join(str((x >> i) & 1) for i in range(width))

    header = "".join("1" * n + "0" for n in (p, w, len(rows)))
    body = "".join(bits(x, p) + bits(y, p) + str(req) + str(allow) + bits(cost, w+1)
                   for x, y, req, allow, cost in rows)
    return header + body + suffix


def inspect(tree, leaves):
    """Collect records bottom up, then measure with actual outside sets."""
    if not isinstance(tree, list):
        raise ValueError("expected a nonempty subtree")
    if len(tree) == 5 and all(type(v) is int for v in tree):
        leaves[tuple(tree)] += 1
        endpoints = set(tree[:2])
        return endpoints, lambda outside: len(endpoints)
    if len(tree) != 2:
        raise ValueError("expected a record or binary fork")
    left, first = inspect(tree[0], leaves)
    right, second = inspect(tree[1], leaves)

    def capacity(outside):
        junction = (left & right) | (outside & (left | right))
        return max(len(junction), first(outside | right), second(outside | left))

    return left | right, capacity


def replay(script, width, tree, rows):
    """Rebuild the ordered grouping from slot contents, including payloads."""
    if not isinstance(script, list) or len(script) > (2*len(rows)+1)*(3*(width+1)+2):
        raise ValueError("invalid or oversized script")
    # Frames carry the live slot dictionary, all names ever introduced
    # in this subtree (including forgotten ones), and its reconstructed tree.
    stack = []
    joins = 0
    for cmd in script:
        if not isinstance(cmd, list) or not all(type(v) is int for v in cmd):
            raise ValueError("expected an integer instruction")
        if cmd == [0]:
            stack.append(({}, set(), None))
            continue
        if not stack:
            raise ValueError("stack underflow")
        slots, support, piece = stack.pop()
        match cmd:
            case [1, x, i]:
                if not 0 <= i <= width or i in slots or x in support:
                    raise ValueError("invalid slot or repeated name at introduction")
                slots[i] = x
                support.add(x)
            case [2, x, i]:
                if slots.get(i) != x:
                    raise ValueError("forget of a missing or mismatched name")
                del slots[i]
                if any(j not in slots for j in range(i)):
                    raise ValueError("forget did not restore the least vacant slot")
            case [3, i, j, req, allow, cost]:
                if i not in slots or j not in slots or piece is not None:
                    raise ValueError("edge needs two live endpoints on a leaf")
                piece = [slots[i], slots[j], req, allow, cost]
            case [4]:
                if not stack:
                    raise ValueError("join lacks a left child")
                left, seen, child = stack.pop()
                if slots != left or support & seen != set(slots.values()):
                    raise ValueError("different slot assignments or unseparated children")
                if child is None or piece is None:
                    raise ValueError("empty grouping below join")
                support.update(seen)
                piece = [child, piece]
                joins += 1
            case _:
                raise ValueError("unknown instruction or wrong arity")
        stack.append((slots, support, piece))

    if len(stack) != 1 or stack[0][0]:
        raise ValueError("expected a single empty root bag")
    if stack[0][1] != {v for row in rows for v in row[:2]}:
        raise ValueError("root support differs from incident names")
    if stack[0][2] != tree:
        raise ValueError("postorder changed the grouping or its records")
    return joins


def physical(case, width, script):
    """Independently price dictionary construction, setup and each close."""
    p, w, rows, suffix = case
    m = len(rows)
    names = {}
    index = m * p + m + 3
    for x, y, *_ in reversed(rows):
        index += 2*p+5
        for v in (y, x):
            index += len(names)*(3*p+4)+3 + 2*p+3
            names[v] = None

    def payload(cmd):
        match cmd:
            case [0] | [4]:
                return 2
            case [1 | 2, _, i]:
                return 4 + i
            case [3, i, j, *_]:
                return 7 + i + j + w
        raise ValueError("unknown command")

    lengths = list(map(payload, script))
    symbols = sum(lengths) + len(script)
    b = width+1
    log = (b+1).bit_length()-1
    bits = 2*(log+3)*(15*b+2) + (log+4)*(7*b+1)+1
    drain = len(suffix) + 2*p + w + m + m*(2*p+w+3)
    ticks = drain + 1 + symbols + 1 + 121*b+20
    n = b+1
    while n > 1:
        ticks += n+1 + n//2+1 + 40*b+8
        n //= 2
    ticks += 2

    # The separate local switch fixture supplies a repeating family
    # of arbitrary completed tables. Count symbols including row ends.
    stack = []
    switches = 0
    arities = [0 if cmd[0] == 0 else 2 if cmd[0] == 4 else 1 for cmd in script]
    for i, arity in enumerate(arities):
        out = (0, 1, 6, 6)[i % 4]
        old = sum(stack.pop() for _ in range(arity)) + 2-arity
        stack.append(out)
        following = 0 if i+1 == len(script) else arities[i+1]
        peek = 0 if i+1 == len(script) else lengths[i+1]
        switches += lengths[i]+1 + 2*peek+2 + old + out+4 + 1
        switches += sum(stack[-j-1]+1 for j in range(following))

    # The serial pass reads the preorder file: a header of width+1 marks,
    # then per node four steps for a leaf, two word lengths plus four for
    # a unary command and eight for a join, each on top of its subtrees.
    def low(x, n):
        return "".join(str((x >> i) & 1) for i in range(n))

    def word(cmd):
        match cmd:
            case [0]:
                return "00"
            case [4]:
                return "01"
            case [1, _, i]:
                return "100" + "1"*i + "0"
            case [2, _, i]:
                return "101" + "1"*i + "0"
            case [3, i, j, req, allow, cost]:
                return "11" + str(req) + str(allow) + "1"*i + "0" + "1"*j + "0" + low(cost, w+1)
            case _:
                raise ValueError("unknown command")

    costs = []
    for i, cmd in enumerate(script):
        arity = 0 if cmd[0] == 0 else 2 if cmd[0] == 4 else 1
        base = 4 if cmd[0] == 0 else 8 if cmd[0] == 4 else 2*lengths[i]+4
        costs.append(sum(costs.pop() for _ in range(arity)) + base)
    serial = width+3+costs[-1]
    pending = "".join("n" + word(cmd) for cmd in reversed(script))

    # The physical query pass forms the directed word from two names in
    # dictionary format, asks it on the columns and restores both registers.
    # Formation and restoration cost one step per name bit plus a mode
    # change each; the probe then costs m(3p+4)+3 steps.
    order = list(reversed(names))[:3]
    directed = {(x, y) for x, y, *_ in rows}
    qbits = "".join("1" if (a, b) in directed else "0" for a in order for b in order)
    queries = len(order)**2 * (2*p + m*(3*p+4) + 3 + 3)
    # The cursor moves one name between dictionary-format tapes in two
    # steps per bit plus two mode changes; each of the first three names
    # is taken onto a register stack and given back.
    moves = 2 * len(order) * (2*p + 2)
    # The sweep enumerates both dictionaries: each pair takes the right name
    # (2p+2), asks it (2p+m(3p+4)+3) and parks it (2p+2); each row loads and
    # parks its left name, exits the row, returns the right names and exits
    # the return; each left name is recalled at the end and two final exits
    # park the probe. The answers are the directed occurrences, row-major.
    d = len(order)
    sweeps = d * (d * (8*p + m*(3*p+4) + 12) + 6*p + 8) + 2
    sbits = "".join("1" if (a, b) in directed else "0" for a in order for b in order)
    # The second sweep costs the same on the transposed view. The matrix
    # pass pops both answer stacks in lockstep, one step per ordered pair
    # plus the exit, and keeps the disjunction: the symmetrized table in
    # row-major order, the order in which the search's links visits the pairs.
    matrix = d*d + 1
    mbits = "".join("1" if ((a, b) in directed or (b, a) in directed) else "0"
                    for a in order for b in order)
    # Links moves each right name three times per pair and each left name
    # three times per row. Add one read per pair, two exits per row, two
    # final exits and two tagged register copies for every retained pair.
    arcs = [(a, b) for a in order for b in order if (a, b) in directed or (b, a) in directed]
    links = d*d*(6*p+7) + d*(6*p+8) + 2 + len(arcs)*(4*p+8)
    # Newest arc first. Each doubled cell contributes both bits, with
    # the output node above the input node and each tag above its name.
    words = "".join("11" + low(a, p) + "10" + low(b, p) for a, b in reversed(arcs))
    lbits = "".join(bit * 2 for bit in words)
    return [list(reversed(names)), index, symbols, ticks, bits, switches, serial, pending, queries, qbits, moves,
            sweeps, sbits, matrix, mbits, links, lbits]


def check(case, line):
    p, w, rows, suffix = case
    a, b, tail, trials, k, width, tree, script, receipt = json.loads(line)
    if not all(type(v) is int for v in (a, b, trials, k, width)):
        raise ValueError("expected integer dimensions and counts")
    if (a, b, tail) != (p, w, suffix):
        raise ValueError("width fields or suffix changed")
    leaves = Counter()
    measured = 0 if tree is None else max(0, inspect(tree, leaves)[1](set()) - 1)
    if leaves != Counter(rows):
        raise ValueError("record multiset changed")
    if width != measured:
        raise ValueError(f"reported width {width}, measured {measured}")

    # Duplicates and orientations collapse for elimination only. A loop
    # requires its vertex to appear but adds no neighbor during elimination.
    names = sorted({v for row in rows for v in row[:2]})
    n = len(names)
    adj = [0] * n
    for x, y, *_ in rows:
        if x != y:
            u, v = names.index(x), names.index(y)
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    t = separator.optimum(tuple(adj))
    if not (1 <= k <= t+1 and t <= width <= 4*k):
        raise ValueError(f"guess {k}, width {width}, optimum {t}")
    if not (0 <= trials <= k*n*3**(3*k+1)) or (trials == 0) != (n <= 4):
        raise ValueError(f"unexpected trial count {trials}")
    joins = replay(script, width, tree, rows)
    if not isinstance(receipt, list) or len(receipt) != 17:
        raise ValueError("expected seventeen receipt fields")
    if type(receipt[15]) is not int:
        raise ValueError("expected an integer links step count")
    if receipt != physical(case, width, script):
        raise ValueError("distinct labels, script, setup, switch, query, cursor, sweep, matrix or links mismatch")
    return k, len(script), joins, receipt


def main():
    if len(sys.argv) == 1:
        for case in cases():
            print(wire(*case))
        return
    [output] = sys.argv[1:]
    guesses = Counter()
    totals = Counter()
    instructions = joins = asked = answered = swept = hits = joined = symmetrized = 0
    arcs = tape_bits = 0
    with open(output) as source:
        for i, (case, line) in enumerate(zip(cases(), source, strict=True), 1):
            try:
                k, steps, forks, receipt = check(case, line)
                totals.update(dict(zip(("index", "symbols", "setup", "trial bits", "close", "serial"),
                                       receipt[1:7], strict=True)))
                totals["queries"] += receipt[8]
                totals["moves"] += receipt[10]
                totals["sweeps"] += receipt[11]
                totals["matrix"] += receipt[13]
                totals["links"] += receipt[15]
                asked += len(receipt[9])
                answered += receipt[9].count("1")
                swept += len(receipt[12])
                hits += receipt[12].count("1")
                joined += len(receipt[14])
                symmetrized += receipt[14].count("1")
                arcs += len(receipt[16]) // (4*case[0]+8)
                tape_bits += len(receipt[16])
                guesses[k] += 1
                instructions += steps
                joins += forks
            except (ValueError, TypeError) as exc:
                raise ValueError(f"fixture {i}: {exc}") from exc
    print("PASS distinct names and exact physical counts", dict(totals))
    print("PASS serial reverse scripts", guesses.total(), "packets")
    print(f"PASS {asked} physical directed queries on the first three dictionary names, {answered} hits")
    print("PASS name moves between dictionary tapes and register stacks on every packet")
    print(f"PASS {swept} enumerated pairs with {hits} hits through the physical sweep on every packet")
    print(f"PASS {joined} symmetrized entries with {symmetrized} hits through the matrix pass on every packet")
    print(f"PASS {arcs} tagged links arcs in stack order, {tape_bits} output bits on {guesses.total()} packets")
    print("PASS Lean packet columns, typed records, suffixes and groupings",
          guesses.total(), dict(guesses))
    print(f"PASS {guesses.total()} numbered scripts, {instructions} instructions, {joins} joins")


if __name__ == "__main__":
    main()
