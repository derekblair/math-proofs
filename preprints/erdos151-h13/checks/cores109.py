"""Minimum branches at 27/84 and selected low cuts at 27/85, cap seven."""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut74 import build
from cut75 import inputs
from cut83 import inputs as high_inputs
from floor127 import departures


def witness():
    """Check one 27/85 example independently of the C++ search.

    Vertex i has neighbors at the set bits of g[i], starting at bit 0.
    Verify the construction from 20/45 table 99 (zero based) as well.
    """
    g = (14745792,23363588,43122722,2498576,13635976,20994052,51405825,
         50856465,36259856,4285568,10881600,42272,36274224,8915528,8422240,
         153602,17044225,21529612,34145290,1454464,67633236,67114251,
         67240499,67134485,67305698,67375556,66060288)
    core = tuple(inputs(20,45).values())[99]
    assert g == build(core, (524372,5387,131635,25621,196834,266692))
    assert len(g) == 27 and sum(x.bit_count() for x in g) == 170
    for i,row in enumerate(g):
        assert 0 <= row < 1 << 27 and not row >> i & 1
        for j in range(i):
            assert row >> j & 1 == g[j] >> i & 1
            if row >> j & 1:
                assert not row & g[j]

    # Partition all independent sets by omitting or taking the largest
    # available vertex. The latter branch deletes its neighbors too.
    sizes, blanks = Counter(), Counter()

    def visit(pool, used, covered):
        if not pool:
            sizes[used] += 1
            if used == 4:
                blanks[23-covered.bit_count()] += 1
            return
        i = pool.bit_length()-1
        rest = pool ^ (1 << i)
        visit(rest, used, covered)
        visit(rest & ~g[i], used+1, covered | g[i])

    visit((1 << 27)-1, 0, 0)
    assert max(sizes) == 7
    assert [sizes[i] for i in range(8)] == [1,27,266,1257,3133,4195,2833,750]
    assert blanks == {5:189,6:1107,7:1308,8:529}
    print('27/85 witness independent sets by size 0 to 7', *(sizes[i] for i in range(8)))
    print('27/85 witness quadruples by blanks 5 to 8', *(blanks[i] for i in range(5,9)))


def emit(extra):
    floors = dict(enumerate([37, 44, 51, 57, 66], 19))
    cases = sorted(departures(27, 84, 6, 12, 94, floors))
    assert cases == [(19,37),(19,38),(19,39),(20,44),(20,45),(20,46),(21,51)]
    sizes = [11,417,10447,15,479,10119,4]
    if extra:
        cases.append((21,52))
        sizes.append(70)
    for (q,c), n in zip(cases, sizes, strict=True):
        tables = (high_inputs if q == 21 else inputs)(q,c).values()
        assert len(tables) == len(set(tables)) == n
        print(q,c,n)
        for g in tables:
            assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
            print(*g)


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([],['--85'],['--witness']):
        raise SystemExit('usage: python3 -IB cores109.py [--85|--witness]')
    if sys.argv[1:] == ['--witness']:
        witness()
    else:
        emit(bool(sys.argv[1:]))
