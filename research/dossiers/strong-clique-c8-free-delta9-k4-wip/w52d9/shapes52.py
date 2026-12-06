# shapes52.py: exterior shapes for cell (5,2) (T = compHalfSum = 2): graphs without isolated vertices whose components c have
# sum floor(|c|/2) = 2 (one component on 4-5 vertices or two on 2-3), by edge count E (native, Neon review pending).
import itertools, collections
def comps(n, es):
    p = list(range(n))
    def f(x):
        while p[x] != x: x = p[x]
        return x
    for a, b in es: p[f(a)] = f(b)
    c = collections.Counter(f(x) for x in range(n)); return list(c.values())
def canon(n, es):
    best = None
    for pm in itertools.permutations(range(n)):
        k = tuple(sorted(tuple(sorted((pm[a], pm[b]))) for a, b in es))
        if best is None or k < best: best = k
    return best
def shapes():
    out = collections.defaultdict(set)
    for n in range(2, 7):
        P = list(itertools.combinations(range(n), 2))
        for r in range(1, len(P) + 1):
            for es in itertools.combinations(P, r):
                if len({x for e in es for x in e}) != n: continue
                cs = comps(n, es)
                if sum(c // 2 for c in cs) != 2: continue
                out[r].add((n, canon(n, es)))
    return out
if __name__ == '__main__':
    S = shapes()
    for E in sorted(S): print(E, len(S[E]), sorted(S[E])[:3])
