"""Group the complete 80-edge search by graph and test unrestricted rows."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pockets109 import isom
import short_pockets as pockets
from seven_extensions import avoiding
from seven66 import pack


def collect(path):
    reps = []
    sizes = Counter()
    cases = Counter()
    for line in path.read_text().splitlines():
        k,*g = map(int,line.split())
        assert len(g)==26 and all(0<=m<1<<26 and not (m>>i&1) for i,m in enumerate(g))
        assert all((m>>j&1)==(n>>i&1) for i,m in enumerate(g) for j,n in enumerate(g))
        assert sum(map(int.bit_count,g))==160 and max(map(int.bit_count,g))==7
        assert pockets.triangle_free(g) and pockets.within_cap(g,7)
        assert k or all(m & (63<<16) for m in g[:16])
        cases[k] += 1
        for i,h in enumerate(reps):
            p = isom(g,h)
            if p:
                assert sorted(p)==list(range(26))
                assert all((m>>j&1)==(h[p[x]]>>p[j]&1)
                           for x,m in enumerate(g) for j in range(26))
                break
        else:
            i = len(reps)
            reps.append(g)
        sizes[i] += 1
    assert cases == {0:205,1:76} and len(reps)==31
    print('cuts, layouts, multiplicities', sorted(cases.items()),len(reps),sorted(sizes.values()))
    return reps


def saved():
    graphs = [list(map(int,line.split())) for line in
              Path(__file__).with_suffix('.txt').read_text().splitlines()]
    assert len(graphs)==31
    return graphs


def main(path):
    maxima = Counter()
    reps = collect(path) if path else saved()
    assert saved()==reps
    sums = [0,0]
    for g in reps:
        assert len(g)==26 and sum(map(int.bit_count,g))==160
        assert pockets.triangle_free(g) and pockets.within_cap(g,7)
        masks = sorted(pockets.maximal_rows(g))
        sevens = [m for m in masks if m.bit_count()==7]
        tags = list(avoiding(masks,sevens,26))
        sums[0] += len(masks)
        sums[1] += len(sevens)
        assert all(tags)
        assert next(pack(tags,6),None) is None
        d = next(n for n in range(7,0,-1) if next(pack(tags,n),None))
        maxima[d] += 1
    assert maxima == {4:8,5:23}
    print('rows, sevens, largest compatible families', *sums,sorted(maxima.items()))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) not in (1,2):
        raise SystemExit('usage: python3 -IB eighty110.py [/absolute/scratch/cuts80]')
    main(Path(sys.argv[1]) if len(sys.argv)==2 else None)
