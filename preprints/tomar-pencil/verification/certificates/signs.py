"""Affine changes of signs, elimination over F3 and missing-value witnesses.

Use +1 for an unset bit and -1 for a set bit. The main arrays have one row
per site in lexicographic order and one column per ternary form.
"""

from collections import deque
from functools import reduce
from itertools import product
from operator import xor

import numpy as np

from packing import packed

F = range(3)
P = list(product(F, repeat=2))
D = range(4)
GENERATORS = [(1, 0, 0, 1, 1, 0), (0, 1, 1, 0, 0, 0), (1, 0, 1, 1, 0, 0)]
FRAMES = [(r, s, x, y, r*h % 3, x*h % 3)
          for r, s, x, y in [(1, 0, 0, 1), (0, 1, 1, 0), (0, 1, 1, 2), (0, 1, 1, 1)]
          for h in F]


def pos(u, y):
    return u*3 + y


def form(d, p):
    u, y = p
    return (u if d == 0 else y + u*(d-1)) % 3


FORMS = np.array([[form(d, p) for p in P] for d in D])
BASIS = np.array([[form(d, p) for p in [(1, 0), (0, 1)]] for d in D], np.int32)


def affine(r, s, x, y, i, j):
    """The permutation of sites and the signed permutation of forms."""
    linear = [((r*u+s*v) % 3, (x*u+y*v) % 3) for u, v in P]
    points = [pos((a+i) % 3, (b+j) % 3) for a, b in linear]
    directions, factors = [], []
    for d in D:
        (e, f), = [(e, f) for e, f in product(D, [1, -1])
                   if all((form(d, p)-f*form(e, q)) % 3 == 0 for p, q in zip(P, linear))]
        directions.append(e)
        factors.append(f)
    return points, directions, factors


def move(signs, g, local):
    p, d, f = affine(*g)
    permuted = signs[p][:, d]
    return permuted * f if local else permuted


def canonical(signs, local):
    """At local sites use all 20 tree edges. At global cells fix only the first sign."""
    s = signs * signs[:, 0:1]
    if local:
        s[:, 1:] *= s[FORMS[1:].T, np.arange(1, 4)]
        s[3:6, 1:] *= s[3, 1]
        s[6:9, 1:] *= s[6, 1]
    return s


def sign(n, k):
    return 1 - 2*((n >> k) & 1)


def indices(local):
    for p, d in product(range(9), range(1, 4)):
        if not local or (p >= 3 and not (p % 3 == 0 and d == 1)):
            yield p, d


def decode(w, local=True):
    a = np.ones((9, 4), dtype=np.int32)
    for i, (p, d) in enumerate(indices(local)):
        a[p, d] = sign(w, i)
    return a


def encode(signs, local=True):
    a = canonical(signs, local)
    return sum(int(a[p, d] < 0) << i for i, (p, d) in enumerate(indices(local)))


def lift(signs):
    """Six rows and three missing side lines in the local dual coordinates."""
    result = np.ones((9, 4), dtype=np.int32)
    for u, y in P[3:]:
        p = pos(u, (-u*y) % 3)
        result[pos(u, y)] = [signs[p, 0]*(3-2*u), *(signs[p, 1+(y+u*j) % 3] for j in F)]
    return result


def image(g, local=True):
    """Evaluate the affine action on words from its values on a binary basis."""
    def action(w):
        return encode(move(decode(w, local), g, local), local)

    z = action(0)
    delta = [action(1 << i) ^ z for i in range(16 if local else 27)]
    return lambda w: reduce(xor, (v for i, v in enumerate(delta) if (w >> i) & 1), z)


def orbits(words, local=True):
    words = set(words)
    images = [image(g, local) for g in GENERATORS]
    while words:
        w = min(words)
        words.remove(w)
        orbit = [w]
        queue = deque([w])
        while queue:
            x = queue.popleft()
            for action in images:
                y = action(x)
                if y not in words:
                    continue
                words.remove(y)
                orbit.append(y)
                queue.append(y)
        yield w, orbit


def arrays(signs):
    """Return the coefficients of the equation A * site + C * offset = B * slope."""
    a = np.zeros((24, 18), np.int32)
    b = np.zeros((24, 12), np.int32)
    c = np.zeros((24, 36), np.int32)
    for d, k, t in product(D, F, [1, 2]):
        i = 6*d + 2*k + t - 1
        b[i, 3*d+k] = t
        for r, s in [(t, 1), (0, -1)]:
            p = pos(k, r) if not d else pos(r, (k-(d-1)*r) % 3)
            a[i, 2*p:2*p+2] += s*signs[p, d]*BASIS[d]
            c[i, 4*p+d] += s
    return a % 3, b, c % 3


def rref(a):
    """Row basis with its coefficients in the original rows, and left kernel."""
    m, n = a.shape
    aug = np.hstack([a, np.eye(m, dtype=np.int32)])
    r = 0
    for i in range(n):
        rows = np.nonzero(aug[r:, i] % 3)[0]
        if not len(rows):
            continue
        j = r + rows[0]
        aug[[r, j]] = aug[[j, r]]
        aug[r] = (aug[r]*aug[r, i]) % 3
        v = aug[:, i:i+1].copy()
        v[r] = 0
        aug = (aug - v*aug[r]) % 3
        r += 1
    return aug[:r, :n], aug[:r, n:], aug[r:, n:]


def solve(a, b):
    """Find rows Y with Y A = B, or report that the row inclusion failed."""
    basis, coeffs, _ = rref(a)
    v = np.array(b).reshape(-1, a.shape[1])
    y = v[:, np.argmax(basis != 0, axis=1)] @ coeffs % 3
    return y if np.array_equal(y @ a % 3, v % 3) else None


SLOPES = np.array([[sign(n, d) for n in range(4096)] for d in range(12)], np.int32)


def asbits(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")


def vec(v):
    return f"⟨{asbits(v == 1)},{asbits(v == 2)}⟩"


def analyze(signs):
    """Group slopes by the site-independent equations and test every available projection."""
    a, b, _ = arrays(signs)
    _, _, keys = rref(a)
    rhs = b @ SLOPES % 3
    groups = (3**np.arange(len(keys)-1, -1, -1)) @ (keys @ rhs % 3)
    probes = []
    ok = np.ones(3**len(keys), dtype=bool)
    for p in range(9):
        test = np.zeros((4, 18), np.int32)
        test[:, 2*p:2*p+2] = BASIS
        directions = [(d, x[0]) for d in D if (x := solve(a, test[d])) is not None]
        if not directions:
            continue
        d, x = directions[0]
        e, y = directions[min(1, len(directions)-1)]
        key = 3*(x @ rhs % 3) + y @ rhs % 3
        for i, j in product(F, repeat=2):
            if d == e and i != j:
                continue
            hit = np.zeros(len(ok), dtype=bool)
            hit[groups[key == i*3+j]] = True
            ok &= hit
            probes.append((~hit, x, y, p, d, e, i, j))
    return keys, probes, np.nonzero(ok)[0]


def proof(keys, probes, required=None):
    """Greedily reuse a failed projection for as many terminal groups as possible."""
    todo = np.ones(3**len(keys), dtype=bool) if required is None else required.copy()
    chosen = []
    tape = np.zeros(len(todo), dtype=np.int32)
    while np.any(todo):
        hit, x, y, p, d, e, i, j = max(probes, key=lambda t: np.count_nonzero(todo & t[0]))
        assert np.any(hit & todo)
        tape[hit & todo] = len(chosen)
        todo &= ~hit
        chosen.append(f"⟨{vec(x)},{vec(y)},({p//3},{p%3}),{d},{e},{i},{j}⟩")
    return (f'⟨[{",".join(map(vec, keys))}],\n    [{", ".join(chosen)}],'
            f'\n    {hex(packed(tape, 8))}⟩')
