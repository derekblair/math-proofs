"""Produce Lean witnesses from sorted mixed-radix rows. The kernel checks the output."""

import argparse
import re
from contextlib import redirect_stdout
from io import StringIO
import itertools
import lzma
from collections import Counter, defaultdict
from math import factorial
from pathlib import Path


def unpack(n, code):
    m = 3 * n // 2
    adjacency = defaultdict(list)
    for delta in range(m, 0, -1):
        code, x = divmod(code, m - delta + 1)
        adjacency[x].append(x + delta)
        adjacency[x + delta].append(x)
    labels = [0]
    # Discovery order gives an earlier neighbor for each vertex after 0.
    for x in labels:
        labels.extend(y for y in adjacency[x] if y not in labels)
    if code or len(labels) != n:
        raise ValueError("bad code or order")
    return [tuple(sorted(labels.index(y) for y in adjacency[x])) for x in labels], labels


def partitions(n, smallest=4):
    if n == 0:
        yield ()
    for size in range(smallest, n + 1, 2):
        for tail in partitions(n - size, size):
            yield (size,) + tail


def graphs(data, order):
    components = defaultdict(list)
    with lzma.open(data, "rt", encoding="ascii") as source:
        for line in source:
            size, digits = line.split()
            n, code = int(size), int(digits, 16)
            if n > order:
                break
            graph, labels = unpack(n, code)
            if n == order:
                yield graph, labels, code
            else:
                components[n].append(graph)

    # Unordered multisets of connected components, with a cut after the first.
    for sizes in partitions(order):
        if len(sizes) < 2:
            continue
        choices = [itertools.combinations_with_replacement(components[n], count)
                   for n, count in Counter(sizes).items()]
        for groups in itertools.product(*choices):
            graph = []
            for component in itertools.chain.from_iterable(groups):
                offset = len(graph)
                graph.extend(tuple(y + offset for y in row) for row in component)
            yield graph, [], sizes[0]


def initial(graph, depth):
    base = 5**depth + 1
    columns = [base**i for i in range(len(graph))]
    values = columns
    for _ in range(depth):
        values = [2 * v + values[i] + values[j] + values[k]
                  for v, (i, j, k) in zip(values, graph)]
    colors = [v // power % base for v, power in zip(values, columns)]
    if len(graph) == 20 and len(set(colors)) == 1:
        for x in range(len(graph)):
            marked = [int(i == x) for i in range(len(graph))]
            for _ in range(10):
                marked = step(graph, marked)
            colors[x] = marked[x]
    return colors


def step(graph, c):
    return [(239 * v + c[i] + c[j] + c[k] + 3)**2 % 2147483647
            for v, (i, j, k) in zip(c, graph)]


def stabilizer(graph, colors):
    program = []
    upper = 1
    while len(set(colors)) < len(graph):
        counts = Counter(colors)
        # One round can leave the partition unchanged and still alter
        # the sums used in the next round.
        refined = colors
        for rounds in (1, 2):
            refined = step(graph, refined)
            if len(set(refined)) > len(counts):
                program.extend([0] * rounds)
                colors = refined
                break
        else:
            size, x = min((counts[c], i) for i, c in enumerate(colors) if counts[c] > 1)
            upper *= size
            program.append(x + 1)
            colors[x] = 2147483647 + x
    return program, upper


def pack(values):
    return sum(x << (5 * i) for i, x in enumerate(values))


def entry(graph, labels, code, depth):
    colors = initial(graph, depth)
    refined = step(graph, colors)
    if len(graph) == 20:
        refined = step(graph, refined)
    key = sum(x**3 for x in refined)
    instructions, upper = stabilizer(graph, colors)
    weight = factorial(len(graph)) // upper
    if len(graph) == 20 and labels:
        return key, weight, hex(code + factorial(30) * pack(x + 1 for x in instructions))
    pairs = []
    if labels:
        edges = sorted((labels[y] - labels[x], x, y)
                       for x, row in enumerate(graph) for y in row if labels[x] < labels[y])
        pairs = [v for _, x, y in edges for v in (x, y)]
    table = pack(itertools.chain.from_iterable(graph))
    fields = [hex(table), hex(code), hex(pack(labels)), hex(pack(pairs)),
              str(instructions).replace(" ", ""), str(key), str(weight)]
    return key, weight, "⟨" + ", ".join(fields) + "⟩"


def blocks(n, depth, disconnected, rows):
    rows.sort()
    if len(set(key for key, _, _ in rows)) != len(rows):
        raise ValueError("fingerprint collision")
    flag = "false" if disconnected else "true"

    def part(start, end):
        low = rows[start][0]
        high = rows[end][0] if end < len(rows) else rows[-1][0] + 1
        name = f"part{n}_{disconnected}_{start}_{end}"
        mass = sum(w for _, w, _ in rows[start:end])
        statement = (f"private theorem {name} :\n"
                     f"    Block {n} {depth} {flag} {low} {high} {end-start} {mass} :=")
        if end - start <= 16:
            print(statement)
            if n == 20 and not disconnected:
                print(f"  block (cubicRows% {n} {depth} [")
                print(",\n".join("    " + e for _, _, e in rows[start:end]) + "]) (by decide +kernel)\n")
            else:
                print("  block [")
                print(",\n".join("    " + e for _, _, e in rows[start:end]) + "] (by decide +kernel)\n")
        else:
            middle = (start + end) // 2
            x, y = part(start, middle), part(middle, end)
            print(statement)
            print(f"  combine {x} {y} (by decide) (by decide)\n")
        return name

    return part(0, len(rows))


def emit(data, n, depth):
    groups = [[], []]
    for graph, labels, code in graphs(data, n):
        groups[int(not labels)].append(entry(graph, labels, code, depth))

    dep = "Input" if n == 20 else "Certificate"
    print(f"""import MathProofs.CubicGraceful.{dep}

/-! Order {n}. The integers are witnesses for the reflected checks in
`Refine.block`. No external program is involved in the proof. -/
namespace CubicGraceful
open Refine

set_option maxHeartbeats {12000000 if n == 20 else 4000000}
set_option maxRecDepth 8000
""")
    x, y = [blocks(n, depth, i, rows) for i, rows in enumerate(groups)]
    mass = sum(w for _, w, _ in groups[0])
    print(f"theorem census{n} : Census {n} {len(groups[0])} {mass} :=\n"
          f"  Refine.close {x} {y} Peel.all{n}\n")
    print("end CubicGraceful")


def split(source, output, order, maximum):
    output.mkdir(exist_ok=True)
    leaf, *nodes = source.split("private theorem ")
    header = leaf.split("namespace CubicGraceful")[0]
    start = "namespace CubicGraceful" + leaf.split("namespace CubicGraceful")[1]
    bodies = {}
    last, goal = nodes[-1].split(f"theorem census{order} :")
    nodes[-1] = last
    for node in nodes:
        bodies[node.split()[0]] = node
    imports = []
    declarations = []

    def refs(body):
        return re.findall(r"part\d+_\d+_\d+_\d+", body)

    def local(name):
        return "".join(local(c) for c in refs(bodies[name])[1:]) + "private theorem " + bodies[name]

    def visit(name):
        _, _, l, h = name.split("_")
        body = bodies[name]
        children = refs(body)[1:]
        if int(h) - int(l) <= maximum:
            part = "Batch" + str(len(imports)).zfill(3)
            imports.append(f"import MathProofs.CubicGraceful.{output.name}.{part}\n")
            text = header + start + "".join(local(c) for c in children)
            text += "theorem " + body + "end CubicGraceful\n"
            (output / (part + ".lean")).write_text(text)
        else:
            for c in children:
                visit(c)
            declarations.append("private theorem " + body)

    for name in refs(goal):
        visit(name)
    text = "".join(imports) + "\n" + start + "".join(declarations)
    text += f"theorem census{order} :" + goal
    output.with_suffix(".lean").write_text(text)


def generate(n, data, directory):
    depth, name, limit = {
        14: (7, "Fourteen", None), 16: (9, "Sixteen", None),
        18: (10, "Eighteen", 3000), 20: (12, "Twenty", 4050),
    }[n]
    output = directory / name
    stream = StringIO()
    with redirect_stdout(stream):
        emit(data, n, depth)
    if limit is None:
        output.with_suffix(".lean").write_text(stream.getvalue())
    else:
        split(stream.getvalue(), output, n, limit)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--codes", type=Path, default=Path(__file__).with_name("codes.txt.xz"))
    parser.add_argument("--order", type=int, choices=[14, 16, 18, 20])
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True)
    for n in ([args.order] if args.order else [14, 16, 18, 20]):
        generate(n, args.codes, args.directory)
