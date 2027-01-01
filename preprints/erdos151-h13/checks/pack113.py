"""Recover the degree-compatible 26/77 restorations *before* any load test.
The instrumentation prints the 26 masks, five sevens and two sixes.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from floor_extensions import canonical_order, vertices
from tight_chain import build
from strike108 import independent


def trace():
    source = (HERE/'quiet111.cpp').read_text()
    marker = '        ++totals.degrees;'
    assert source.count(marker) == 1
    print(source.replace(marker, marker + '''
        #pragma omp critical
        {
            for (auto v:g) std::cerr<<v<<" ";
            for (auto v:chosen) std::cerr<<v<<" ";
            std::cerr<<std::endl;
        }'''), end='')


def check(lines):
    inputs, sizes, cuts = Counter(), Counter(), Counter()
    for raw in lines:
        data = list(map(int, raw.split()))
        assert len(data) == 33
        table, rows = data[:26], data[26:]
        assert table[25] == (1<<25)-(1<<18)
        mass = sum((r & ((1<<18)-1)).bit_count() for r in table[:18])
        assert mass in (60, 62)
        inputs[mass//2] += 1
        assert [r.bit_count() for r in rows] == [7]*5+[6]*2
        g = build(table, rows)
        d = [r.bit_count() for r in g]
        assert sorted(d) == [7]*10+[8]*24
        rep, order = canonical_order(g)
        assert sorted(order) == list(range(34))
        assert all(rep[i] == sum(1<<j for j,y in enumerate(order) if g[x]>>y & 1)
                   for i,x in enumerate(order))
        sizes[rep] += 1
    assert inputs == {30:276,31:125} and len(sizes) == 45
    records = []
    for g,n in sorted(sizes.items()):
        price, i = max((sum(g[j].bit_count() for j in vertices(r)),i)
                       for i,r in enumerate(g) if r.bit_count()==8)
        nine = independent(g,(1<<34)-1,9)
        cuts[nine,131-price] += n
        assert price >= 63
        records.append(f'({list(g)}, {i})')
    return '[\n    ' + ',\n    '.join(records) + ']', inputs, sizes, cuts


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--trace'], ['--emit']):
        raise SystemExit('usage: python3 -IB pack113.py [--trace | --emit]')
    if sys.argv[1:] == ['--trace']:
        trace()
        sys.exit()
    data, inputs, sizes, cuts = check(sys.stdin)
    if sys.argv[1:] == ['--emit']:
        print(data)
    else:
        path = HERE.parents[2]/'lean/MathProofs/Erdos151/RamseyPack113.lean'
        assert path.read_text().split('def records : List (List ℕ × ℕ) :=\n',1)[1].split('\n\n',1)[0] == data
        print('26/77 restored records match Lean',sha256(data.encode()).hexdigest())
        print('inner edges and multiplicities', sorted(inputs.items()))
        print('number of numbered representatives',len(sizes))
        print('representative frequencies', sorted(Counter(sizes.values()).items()))
        print('independent nine, minimum cut at an eight, multiplicities', sorted(cuts.items()))
