"""One graph containing every triangle-free extension of the 129-edge base.
For each original edge, exhibit nine vertices inducing just this edge.
"""
from itertools import combinations
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cover94 import BASE, vertices


def envelope():
    extras = [(i,j) for i,j in combinations(range(34),2)
              if not BASE[i]>>j & 1 and not BASE[i]&BASE[j]]
    graph = list(BASE)
    for i,j in extras:
        graph[i] |= 1<<j
        graph[j] |= 1<<i
    return graph


def nine(g, i, j):
    pool = ((1<<34)-1) & ~(g[i]|g[j])

    def extend(left, t):
        if len(t)==9:
            return t
        while len(t) + left.bit_count() >= 9:
            b = left & -left
            k = b.bit_length()-1
            left ^= b
            result = extend(left & ~g[k], t+[k])
            if result:
                return result
    return extend(pool,[i,j])


def source():
    g = envelope()
    assert sum(map(int.bit_count,g)) == 284
    tests = []
    for i,r in enumerate(BASE):
        for j in vertices(r):
            if i<j:
                t = nine(g,i,j)
                assert t and len(set(t))==9
                assert [(x,y) for x,y in combinations(t,2) if g[x]>>y & 1] == [(i,j)]
                tests.append(f'({i}, {j}, {t})')
    assert len(tests)==129
    return ('def graph : List ℕ :=\n  '+str(g)+'\n\n'
            'def tests : List (P × P × List P) :=\n  ['+',\n   '.join(tests)+']')


if __name__=='__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--emit']):
        raise SystemExit('usage: python3 -IB envelope113.py [--emit]')
    body = source()
    if sys.argv[1:]:
        print(body)
    else:
        path = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyEnvelope113.lean'
        assert body in path.read_text()
        print('129 edges, 13 additions, 129 witnesses match Lean',sha256(body.encode()).hexdigest())
