"""Check the scalar inequalities and the list filter of RamseyEndpointGainTests."""
from ast import literal_eval
from itertools import combinations, combinations_with_replacement
from pathlib import Path

PAIRS = tuple(combinations(range(6), 2))


def floor(n, first):
    """Restored order n, with the shorter of two omitted rows deleted first."""
    assert 22 <= n <= 28 and first <= 7
    edges = (42, 49, 56, 65, 74, 83, 93)[n-22]
    if first == 6 and n in (25, 26):
        assert 41-2-first-1-n == (7 if n == 25 else 6)
        edges += 1
    return edges + (n == 27)


def strong_checks():
    # At s=39 the only possible lengths are 666777 and 666678.
    # At each row of eight, at most one mark is absent.
    for lengths in combinations_with_replacement(range(6, 9), 6):
        if sum(lengths) != 39:
            continue
        bad = 0
        for a, b in PAIRS:
            u, v = lengths[a], lengths[b]
            for overlap in range(min(u, v)+1):
                n = 38-u-v+overlap
                if n > 28:
                    continue
                edges = floor(n, u)
                assert edges >= 9*n-160
                if edges == 9*n-160:
                    assert u > 6 or (v == 8 and not overlap)
            bad += u > 6
        bad += lengths.count(8)
        assert bad <= 3
        print('row lengths', lengths, 'net bonus at least', 15-bad)

    # The loaded ledger with B>=12 requires 16t+4Q+R <= 28+w.
    assert 28*39-1040-2*12 == 28
    assert all((39+t-34)**2 + 56 < 32*t for t in range(5, 9))
    assert 16*4-28 == 36
    # p=21. Split at a maximum-degree vertex of nine doubles.
    # At degree five the bound of 37 rounds down by evenness.
    assert max((9-n)*n + n + (8-n)*4 for n in (5, 6, 7)) == 37
    # At equality R=0. The group sizes at a repeated pair total at
    # least five, so all labels differ and the distinct bound applies.
    assert 4+(21-16) > 8 and 3*36+7*9 > 9*9+72
    # p=22. A triple with a neighbors among seven doubles, charge i.
    cases = [(a, i, l, c)
             for a in range(5) for i in range(2)
             for l in range((7-a)*(2+i)+1) for c in range((7-a)**2//2+1)
             if 2*(c+2*l) <= 49 and 4*a+c+2*l >= 36+4*i]
    assert cases == [(3, 0, 8, 8)]
    # Each of the four outside vertices sees two of three, so c=0.
    assert 4*2 == 8 and 2+2 > 3
    # p=23 and 24 use Low127.upper and three_surplus directly.
    assert 32 < 36 and 8*4-4 < 36
    source = Path(__file__).resolve().parents[3]/'lean/MathProofs/Erdos151/RamseyEndpointLists.lean'
    rows = literal_eval(source.read_text().split('def at131 : List Counts :=')[1]
                        .split('def at132')[0].strip())
    before = {(t, p, s) for t, p, s in rows if t < 6 and s >= 39
              and not (s == 39 and t == 5 and p >= 21)}
    after = {z for z in before if z[2] > 39 or z[0] <= 3}
    assert len(before) == 30 and len(after) == 24
    assert before-after == {(4, p, 39) for p in range(21, 25)} | {(5, 19, 39), (5, 20, 39)}
    assert {z for z in after if z[2] == 39} == {(3, 23, 39), (3, 24, 39)}
    print('131 edges: 30 to 24, removed', sorted(before-after))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    strong_checks()
