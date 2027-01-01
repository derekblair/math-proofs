"""Check integer weights on all 33 listed pockets. No LP solver is used.
Each line for the 80-edge pockets gives b followed by mask:weight pairs.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from pockets110 import literal, independent, maximal_rows, price, passes
from eighty110 import saved


def entries():
    for tag,b in [('first',17), ('second',8)]:
        yield literal(109,tag), b, literal(110,tag+'Weights')
    lines = Path(__file__).with_suffix('.txt').read_text().splitlines()
    for g,line in zip(saved(),lines,strict=True):
        b,*ps = line.split()
        yield g,int(b),[tuple(map(int,p.split(':'))) for p in ps]


def source():
    return ('def entries : List (List ℕ × ℕ × List (ℕ × ℕ)) :=\n  ['+
            ',\n   '.join(f'({g}, {b}, {ps})' for g,b,ps in entries())+']')


def check():
    costs = Counter()
    totals = Counter()
    for i,(g,b,ps) in enumerate(entries()):
        assert len(g)==26 and sum(map(int.bit_count,g))==(158 if i<2 else 160)
        assert all(0<r<1<<26 and not (r>>j & 1) for j,r in enumerate(g))
        for x,r in enumerate(g):
            for y,s in enumerate(g):
                assert (r>>y & 1)==(s>>x & 1)
                if r>>y & 1:
                    assert r&s==0
        all_sets = list(independent(g))
        assert max(map(int.bit_count,all_sets))==7
        rows = sorted((r,r.bit_count()) for r in maximal_rows(g))
        assert len(ps)==len(dict(ps)) and all(w>0 for _,w in ps) and passes(rows,ps,b)
        floor = min(price(x,ps) for x in all_sets)
        weight = sum(w for _,w in ps)
        assert floor >= b and weight < 7*b
        print(i,len(all_sets),len(rows),len(ps),weight,b,floor,7*b-weight)
        if i>=2:
            costs[b]+=1
            totals.update(sets=len(all_sets),maximal=len(rows),terms=len(ps),weight=weight)
    assert costs == {3:1,4:8,5:13,6:9}
    print('80 edges, b and multiplicity',sorted(costs.items()))
    print('80 edges, totals',sorted(totals.items()))
    data = source()
    path = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyPocket113.lean'
    assert data in path.read_text()
    print('33 price lists match Lean',sha256(data.encode()).hexdigest())


if __name__=='__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--emit']):
        raise SystemExit('usage: python3 -IB pocket113.py [--emit]')
    if sys.argv[1:]:
        print(source())
    else:
        print('id sets maximal terms weight b minimum slack')
        check()
