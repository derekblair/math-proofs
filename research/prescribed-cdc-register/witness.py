"""Find the leaf-product witnesses in rows.txt and write them to stdout.

Every row number is a bit position in a packed column. The Lean verifier
also checks the cut bounds, so they are unnecessary during this search.
"""
from collections import defaultdict
from itertools import permutations
import sys


def position(line):
    return line - 1 if line <= 56 else line + 199


def thin(x):
    common = 65535
    for u in range(16):
        row = (x >> (16 * u)) & 65535
        if row == 65535:
            return False
        common &= row
    return not common


def product(x, i):
    result = 0
    leaf = (1 << i) % 16
    while x:
        bit = x & -x
        x ^= bit
        u, v = divmod(bit.bit_length() - 1, 16)
        r = u ^ v ^ leaf
        result |= (1 << (16*r + v)) | (1 << (16*r + (v ^ r)))
    return result


def codes():
    # The permutation is the composition of four swaps.
    code = {}
    for n in range(625):
        t = n
        p = list(range(5))
        for j in range(4):
            t, k = divmod(t, 5)
            p[j], p[k] = p[k], p[j]
        code.setdefault(tuple(p), n)
    return code


def inverse_tables(p):
    # Pull each target byte back to its contribution in the stored grid.
    bit = []
    for i in range(256):
        u, v = divmod(i, 16)
        u |= (u.bit_count() % 2) << 4
        v |= (1 - v.bit_count() % 2) << 4
        a = sum(((u >> p[j]) & 1) << j for j in range(4))
        b = sum(((v >> p[j]) & 1) << j for j in range(4))
        bit.append(1 << (16*a + b))
    tables = []
    for j in range(0, 256, 8):
        row = [0]
        for n in bit[j:j+8]:
            row += [x | n for x in row]
        tables.append(row)
    return tables


def generate(rows):
    targets = defaultdict(list)
    for x, q in rows.items():
        if thin(x):
            for mark in range(5):
                targets[product(x, mark)].append((mark, q))
    packed = {z: z.to_bytes(32, 'little') for z in targets}
    groups = defaultdict(list)
    code = codes()
    for p in permutations(range(5)):
        tables = inverse_tables(p)
        found = []
        for z, buf in packed.items():
            y = sum(table[b] for table, b in zip(tables, buf))
            if y in rows:
                for mark, q in targets[z]:
                    groups[mark, code[p]].append(q * 65536 + rows[y])
                found.append(z)
        for z in found:
            del packed[z]
    if packed:
        raise ValueError("missing representative")
    for (mark, e), values in sorted(groups.items()):
        values.sort()
        for j in range(0, len(values), 96):
            print(mark, e, *values[j:j+96])


if __name__ == '__main__':
    rows = {}
    for line, text in enumerate(sys.stdin):
        if line:
            *words, _ = text.split()
            x = sum(int(w) << (64*i) for i, w in enumerate(words))
            rows[x] = position(line)
    generate(rows)
