"""Normalize a supplied rooted tree decomposition into a postorder program."""
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Node:
    bag: tuple[int, ...]
    children: tuple[int, ...] = ()
    edge: tuple[int, int] | None = None


def normalize(n, edges, bags, parents):
    """Vertices 0..n-1, increasing edge pairs, root 0 with parent None.

    Parents precede children. Validate before emitting any instructions.
    """
    if n < 0 or not bags or len(bags) != len(parents) or parents[0] is not None:
        raise ValueError("expected a nonempty rooted tree")
    bags = list(map(frozenset, bags))
    children = [[] for _ in bags]
    owned = [[] for _ in bags]
    seen = set()
    owner = {}
    for i, bag in enumerate(bags):
        if any(v < 0 or v >= n for v in bag):
            raise ValueError("vertex outside graph")
        if i:
            p = parents[i]
            if p is None or not 0 <= p < i:
                raise ValueError("parents must precede children")
            children[p].append(i)
            if (bag & seen) - bags[p]:
                raise ValueError("disconnected vertex occurrences")
        seen.update(bag)
        for pair in combinations(sorted(bag), 2):
            owner.setdefault(pair, i)
    if len(seen) != n:
        raise ValueError("missing vertex")
    for edge in edges:
        if edge not in owner:
            raise ValueError("uncovered, repeated or noncanonical edge")
        owned[owner.pop(edge)].append(edge)

    program = []

    def emit(bag, inputs=(), edge=None):
        program.append(Node(tuple(sorted(bag)), inputs, edge))
        return len(program) - 1

    def align(index, target):
        current = set(program[index].bag)
        for v in sorted(current - target):
            current.remove(v)
            index = emit(current, (index,))
        for v in sorted(target - current):
            current.add(v)
            index = emit(current, (index,))
        return index

    roots = {}
    for i in reversed(range(len(bags))):
        bag = bags[i]
        sides = [align(roots.pop(j), bag) for j in children[i]]
        top = sides[0] if sides else align(emit(()), bag)
        for side in sides[1:]:
            top = emit(bag, (top, side))
        for edge in owned[i]:
            top = emit(bag, (top,), edge)
        roots[i] = top
    align(roots[0], frozenset())
    return program
