"""Reference decoder for port-grammar-replay.py terms, with explicit vertex witnesses.

Records are a postfix stream: one frozenset of oriented label pairs per
union. Leaf selection is the covered set. Vertices and labels are integers.
"""
from dataclasses import dataclass


class InvalidRecord(ValueError):
    pass


@dataclass
class State:
    labels: dict
    edges: set
    ports: dict  # label -> unmatched vertex
    pairs: set


def edge(x, y):
    return (min(x, y), max(x, y))


def relabel(mapping, f):
    result = {f(i): x for i, x in mapping.items()}
    if len(result) != len(mapping):
        raise InvalidRecord("rename collision")
    return result


def union(left, right, record):
    if left.labels.keys() & right.labels.keys():
        raise InvalidRecord("overlapping supports")
    a, b = left.ports.copy(), right.ports.copy()
    pairs = left.pairs | right.pairs
    for i, j in record:
        if i not in a or j not in b:
            raise InvalidRecord("missing or reused port")
        pairs.add(edge(a.pop(i), b.pop(j)))
    if a.keys() & b.keys():
        raise InvalidRecord("residual collision")
    return State(left.labels | right.labels, left.edges | right.edges, a | b, pairs)


def evaluate(term, covered, records):
    stream = iter(records)

    def visit(t):
        if t[0] == 'v':
            _, x, i = t
            return State({x: i}, set(), {i: x} if x in covered else {}, set())
        if t[0] == 'u':
            left, right = visit(t[1]), visit(t[2])
            record = next(stream, None)
            if record is None:
                raise InvalidRecord("missing record")
            return union(left, right, record)
        kind, a, b, child = t
        state = visit(child)
        if kind == 'r':
            def f(i):
                return b if i == a else i
            state.ports = relabel(state.ports, f)
            state.labels = {x: f(i) for x, i in state.labels.items()}
        elif kind == 'j' and a != b:
            state.edges.update(edge(x, y) for x, i in state.labels.items() if i == a
                               for y, j in state.labels.items() if j == b)
        else:
            raise InvalidRecord("invalid operation")
        return state

    root = visit(term)
    if any(True for _ in stream) or not covered <= root.labels.keys():
        raise InvalidRecord("unused input")
    return root


def decode(term, covered, records):
    root = evaluate(term, covered, records)
    if root.ports or not root.pairs <= root.edges:
        raise InvalidRecord("incomplete matching or absent edge")
    return frozenset(root.pairs)


def encode(term, matching):
    """Project an ordinary matching to the labels at each separating union."""
    records = []

    def visit(t):
        if t[0] == 'v':
            return {t[1]: t[2]}
        if t[0] == 'u':
            left, right = visit(t[1]), visit(t[2])
            records.append(frozenset((left[x], right[y]) for u, v in matching
                                     for x, y in ((u, v), (v, u))
                                     if x in left and y in right))
            return left | right
        kind, a, b, child = t
        labels = visit(child)
        if kind == 'r':
            return {x: b if i == a else i for x, i in labels.items()}
        return labels

    visit(term)
    return frozenset(x for pair in matching for x in pair), tuple(records)
