"""Generate stack fixtures or independently check trimmed files and slot sweeps."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys


def unary(i):
    return "1" * i + "0"


def encode(tree):
    if tree is None:
        return ""
    if type(tree) is int:
        return unary(tree)
    left, right = tree
    return "F" + encode(left) + encode(right)


def parse(code, m):
    """Decode a single full tree. Reject empty children and reused addresses."""
    seen = set()
    pos = 0

    def take():
        nonlocal pos
        if pos == len(code):
            raise ValueError("short subtree")
        if code[pos] == "F":
            pos += 1
            return [take(), take()]
        end = code.find("0", pos)
        if end < 0 or set(code[pos:end]) - {"1"}:
            raise ValueError("invalid unary index")
        i = end - pos
        if i >= m or i in seen:
            raise ValueError("reused or invalid address")
        seen.add(i)
        pos = end+1
        return i

    tree = take() if code else None
    if pos != len(code) or len(seen) != m:
        raise ValueError("extra subtree or missing address")
    return tree


def shapes(leaves):
    if leaves == 1:
        yield "L"
    for i in range(1, leaves):
        for left in shapes(i):
            for right in shapes(leaves-i):
                yield "F"+left+right


def artificial():
    # All allocations of up to three occurrences on small full bag trees.
    # Include empty roots, empty internal chains and either empty child.
    for leaves in range(1, 5):
        for tags in shapes(leaves):
            for m in range(4):
                for owners in product(range(len(tags)), repeat=m):
                    tape = "".join(tag+"".join(str(int(o == j)) for o in owners)
                                   for j, tag in enumerate(tags))
                    stack = []
                    for j in reversed(range(len(tags))):
                        parts = []
                        chain = None
                        for i in reversed(range(m)):
                            if owners[i] == j:
                                chain = i if chain is None else [i, chain]
                        parts.append(chain)
                        if tags[j] == "F":
                            parts.extend([stack.pop(), stack.pop()])
                        items = [x for x in parts if x is not None]
                        tree = items.pop() if items else None
                        while items:
                            tree = [items.pop(), tree]
                        stack.append(tree)
                    yield tape[::-1], stack.pop()


def slots():
    # Every partial injection, including inherited slots after fresh requests.
    for b in range(1, 5):
        for q in range(b+1):
            for src in product(range(-1, b), repeat=q):
                taken = {x for x in src if x != -1}
                if len(taken) != q - src.count(-1):
                    continue
                spare = iter(sorted(set(range(b)) - taken))
                dest = [next(spare) if i == -1 else i for i in src]
                req = "".join("0" if i == -1 else "1"+unary(i) for i in src)
                for drop in "01":
                    for mask in product("01", repeat=q):
                        if q == 4 and mask not in (tuple(s) for s in ("0000", "1111", "1010", "0101")):
                            continue
                        yield b, src, dest, req, drop, "".join(mask)


def check_slots(b, src, dest, req, drop, mask):
    file = "".join(map(unary, dest))
    picked = [i for i, k in zip(dest, mask) if k == "1"]
    fields = "".join(map(unary, reversed(picked)))
    body = "".join("10"+drop+unary(i)+"F" for i in picked) + "00F1"
    # Reserve the inherited slots. Then copy or visit each least vacancy once.
    prepare = b+1+sum(1 if i == -1 else 2*i+4 for i in src)+1+len(req)+1
    cursor = 0
    scan = b+2
    for x, i in zip(src, dest):
        if x == -1:
            scan += (i-cursor)+2*i+4
            cursor = i+1
        else:
            scan += i+2
    shared = prepare+scan+1
    edit = 2*len(file)+len(src)+2
    dress = sum(i+(5 if k == "1" else 2) for i, k in zip(dest, mask))
    return [shared+edit, shared+dress, file[::-1], fields, drop*len(picked), body]


def emit(owners):
    for line in owners:
        print("T", json.loads(line)[4])
    for tape, _ in artificial():
        print("T", tape)
    for b, _, _, req, drop, mask in slots():
        print("S", b, req or "-", drop, mask or "-")


def compare(observed, wanted):
    if type(observed) is not list or len(observed) != len(wanted):
        raise ValueError("receipt size")
    for x, y in zip(observed, wanted):
        if type(x) is not type(y) or x != y:
            raise ValueError(f"received {x!r}, expected {y!r}")


def verify(groups, owners, results):
    totals = Counter()
    def trees():
        for tree, receipt in zip(groups, owners, strict=True):
            yield json.loads(receipt)[4], json.loads(tree)[4]
        yield from artificial()

    for tape, shape in trees():
        code = encode(shape)
        m = tape.count("1")
        bags = tape.count("L")+tape.count("F")
        # Each address i occurs exactly once and costs 2*i+2 extra steps.
        steps = bags*(3*m+4)+tape.count("F")+m*(m+1)+1
        if len(code) != m*(m+1)//2+max(0, m-1):
            raise ValueError("shape or index volume")
        actual = json.loads(next(results))
        if parse(actual[1], m) != shape:
            raise ValueError("wrong shape or leaf order")
        compare(actual, [steps, code])
        totals.update(trees=1, addresses=m, forks=max(0, m-1), trim_steps=steps,
                      symbols=len(code))
        for i, c in enumerate(code):
            bad = code[:i] + ("0" if c != "0" else "1") + code[i+1:]
            try:
                if parse(bad, m) != shape:
                    raise ValueError("wrong shape or leaf order")
            except ValueError:
                totals["rejected"] += 1
            else:
                raise ValueError("accepted a changed address symbol")
    for args, result in zip(slots(), results, strict=True):
        expected = check_slots(*args)
        compare(json.loads(result), expected)
        totals.update(junctions=1, edit_steps=expected[0], dress_steps=expected[1])
    print("PASS physical addresses and slot sweeps", dict(totals))


def main(root, *args):
    root = Path(root)
    with (root / "ownership.jsonl").open() as owners:
        if not args:
            emit(owners)
        else:
            with (root / "groups.jsonl").open() as groups, open(args[0]) as results:
                verify(groups, owners, results)


if __name__ == "__main__":
    main(*sys.argv[1:])
