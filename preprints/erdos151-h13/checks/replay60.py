"""Parse the emitted certificate and check all of its budgets using vertex sets."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3] / 'lean' / 'MathProofs' / 'Erdos151'
V = set(range(60))


def replay():
    matrix = int(re.search(r'0x[0-9a-f]+', (ROOT / 'RamseyWitness60.lean').read_text())[0], 16)
    neighbors = [{y for y in V if matrix >> (60*x+y) & 1} for x in range(60)]
    source = (ROOT / 'RamseyWitness60Tree.lean').read_text()
    chunks = {}
    used = set()
    covers = splits = 0

    def walk(tokens, pool, k):
        nonlocal covers, splits
        assert next(tokens) == '('
        node = next(tokens)
        val = int(next(tokens))
        if node == 'fork':
            splits += 1
            assert k and val in pool
            walk(tokens, pool - {val}, k)
            walk(tokens, pool - {val} - neighbors[val], k-1)
        else:
            assert node == 'leaf'
            covers += 1
            for _ in range(k):
                val, a = divmod(val, 60)
                val, b = divmod(val, 60)
                assert a == b or b in neighbors[a]
                pool = pool - {a, b}
            assert not pool and not val
        assert next(tokens) == ')'

    for block in source.removesuffix('end Erdos151.Witness60\n').split('theorem ')[1:]:
        header, rest = block.split(' :=\n  ', 1)
        name, _, kind, excluded, k = header.split()
        assert name not in chunks and kind == 'Cap'
        k = int(k)
        pool = {x for x in V if not int(excluded) >> x & 1}
        chunks[name] = (pool, k)
        fn, child = rest.split(' (s := ' + excluded + ') (k := ' + str(k) + ')', 1)
        if fn == 'fork_cap':
            pivot, left, right = child.strip().replace('(by decide)', '').split()
            v = int(pivot)
            assert v in pool and k > 0
            splits += 1
            assert chunks[left] == (pool - {v}, k)
            assert chunks[right] == (pool - {v} - neighbors[v], k-1)
            used.update((left, right))
        else:
            assert fn == 'Tree.sound'
            data, end = child.split('(by decide +kernel)')
            assert not end.strip()
            tokens = iter(data.replace('(', ' ( ').replace(')', ' ) ').split())
            walk(tokens, pool, k)
            assert next(tokens, None) is None
    assert set(chunks) - used == {'cap'} and chunks['cap'] == (V, 12)
    assert covers == splits + 1
    print(len(chunks), 'statements,', splits, 'splits,', covers, 'leaf budgets passed')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    replay()
