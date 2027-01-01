"""Execute emitted, name-free slot scripts with the signed Python tables.

With no arguments, print packets. Given columns.jsonl and routed.jsonl,
independently reattach new payloads to the column audit's named scripts,
compare every symbol, then consume only the routed symbols. The oracle
uses the original names. The table operations see only live slot numbers.
"""
from collections import Counter
import json
from pathlib import Path
from runpy import run_path
import sys

columns = run_path(str(Path(__file__).with_name("urm-column-audit.py")))
packet = columns["groups"]["packet"]
dp = packet["dp"]


def cases():
    for n, case in enumerate(columns["cases"]()):
        p, w, rows, tail = case
        if n < 12:
            yield case
            continue
        i = n - 12
        w = 104 if i >= 1024 else 4
        unit = 2**100 if i >= 1024 else 4
        rows = [(x, y, int(i % 7 == 1 and j == 0), int((i+j) % 9 != 1),
                 (-unit, 0, 1, unit, 0)[(i+j) % 5]) for j, (x, y, *_) in enumerate(rows)]
        yield p, w, rows, tail


def command(bits, w, b):
    if bits == "00":
        return (0,)
    if bits == "01":
        return (4,)
    reader = packet["Reader"](bits)
    if reader.take(2) == "11":
        req, allow = reader.unsigned(1), reader.unsigned(1)
        i, j = reader.unary(), reader.unary()
        result = (3, i, j, req, allow, reader.signed(w+1))
        slots = (i, j)
    elif bits.startswith("10"):
        op = 1 + reader.unsigned(1)
        slots = (reader.unary(),)
        result = (op, *slots)
    else:
        raise ValueError("bad command")
    if reader.pos != len(bits) or max(slots) >= b:
        raise ValueError("bad field length or slot number")
    return result


def run(tape, w, b):
    if not tape.startswith("n") or set(tape) - set("n01"):
        raise ValueError("invalid tape")
    stack = []
    for bits in reversed(tape.split("n")[1:]):
        match command(bits, w, b):
            case (0,):
                stack.append(((), {((), ()): (0, (1,))}))
            case (4,):
                right, y = stack.pop()
                left, x = stack.pop()
                if left != right:
                    raise ValueError("different live slots at join")
                stack.append((left, dp.join(left, x, y)))
            case (3, i, j, req, allow, score):
                bag, x = stack.pop()
                if i == j or i not in bag or j not in bag:
                    raise ValueError("invalid endpoints")
                stack.append((bag, dp.edge(bag, x, i, j, req, not allow, score)))
            case (op, i):
                bag, x = stack.pop()
                if (op == 1) == (i in bag):
                    raise ValueError("invalid slot edit")
                dest = tuple(sorted(set(bag) ^ {i}))
                stack.append((dest, dp.align(bag, dest, x)))
    [(bag, x)] = stack
    if bag or x.keys() - {((), ())}:
        raise ValueError("nonempty boundary")
    return x.get(((), ()))


def expected(script, rows):
    """On simple inputs, use the original orientation to find the new fields."""
    data = {(x, y): fields for x, y, *fields in rows}
    stack, result = [], []
    for cmd in script:
        match cmd:
            case [0]:
                stack.append({})
            case [1, x, i]:
                stack[-1][i] = x
            case [2, _, i]:
                del stack[-1][i]
            case [3, i, j, *_]:
                cmd = [3, i, j, *data[stack[-1][i], stack[-1][j]]]
            case [4]:
                stack.pop()
        result.append(cmd)
    return result


def check(base, routed):
    stats = Counter()
    with open(base) as a, open(routed) as z:
        for i, (case, ref, line) in enumerate(zip(cases(), a, z, strict=True)):
            p, w, rows, tail = case
            width, script = json.loads(ref)[5:8:2]
            b, ticks, moves, tape = json.loads(line)
            if i >= 12:
                script = expected(script, rows)
            serial, raw = columns["physical"](case, width, script)[6:8]
            m = len(rows)
            tri = m*(m+1)//2
            length = max(0, m-1) + tri
            pickup = 2*m*(w+3) + 2*length + tri*(3*w+6) + m + 2*w + 6
            if (b, ticks, moves, tape) != (width+1, pickup+length+6, serial, raw):
                raise ValueError(f"case {i} changed the routed script or timing")
            stats.update(packets=1, routing=ticks, serial=moves, commands=len(script))
            if i < 12:
                continue
            answer = run(tape, w, b)
            d = len(script)
            exact = packet["oracle"](rows, d)
            if answer is not None:
                score, hist = answer
                answer = score, list(hist) + [0]*(d+1-len(hist))
            if answer != exact:
                raise ValueError(f"case {i} gave {answer} instead of {exact}")
            stats.update(comparisons=1, infeasible=exact is None,
                         tied=exact is not None and sum(exact[1]) > 1,
                         joins=sum(c == [4] for c in script))
    print("PASS routed slot scripts and signed matching buckets", dict(stats))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for case in cases():
            print(columns["wire"](*case))
    else:
        check(*sys.argv[1:])
