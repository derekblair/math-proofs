"""Remove a single blank of degree five, testing all 26/80 pockets.

At k positive the first three gaps are covered by the ordinary 79
search. At k zero the gap sum is eight. Use all 15 special join
prefixes, dropping the requirement that some private miss all doubles.
"""
import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import short_pockets as P


def complete(graph, k, counts):
    choices = [(16+i,16+j) for i,j in combinations(range(6),2)
               if set(P.PAIRS[i]).isdisjoint(P.PAIRS[j])]
    assert len(choices) == 3 and 0 <= k <= 3
    for out in P.add_edges(graph, choices, k):
        if max(map(int.bit_count,out[16:])) > 5 or not P.within_cap(out,7):
            continue
        g = P.restore(out)
        assert sum(map(int.bit_count,g)) == 160 and P.triangle_free(g) and P.within_cap(g,7)
        counts['graphs',k] += 1
        if records:
            print(k,*g,file=records,flush=True)
        sevens = [m for m in P.independent_masks(g) if m.bit_count() == 7]
        # The blank has no marked neighbors. All its neighbors have
        # degree at most six before addition. Its five neighbors must
        # be independent and meet every independent seven.
        eligible = sum(1<<i for i in range(22) if g[i].bit_count()<7)
        for mask in P.independent_masks(g):
            if mask.bit_count() != 5 or mask & ~eligible:
                continue
            counts['rows',k] += 1
            assert any(not mask & m for m in sevens)



def visit(edges, options, slack, counts, limit):
    ab, ac, ad, bc, bd, cd = edges
    first, second, third, fourth = options
    left = [(p,q) for p,q in product(first,second) if P.compatible(cd,p[2],q[2])]
    right = [(r,s,g) for r,(s,g) in product(third,fourth) if P.compatible(ab,r[0],s[0])]
    if not left or not right:
        return
    graph = None
    for (p,q),(r,s,gap) in product(left,right):
        if not (P.compatible(ad,p[0],s[2]) and P.compatible(bd,p[1],r[2])
                and P.compatible(ac,q[0],s[1]) and P.compatible(bc,q[1],r[1])):
            continue
        assert (slack-gap)%2 == 0
        k = 80-limit+(slack-gap)//2
        assert (limit == 80) == (k == 0)
        if k > 3:
            continue
        counts['triangles_ok',k] += 1
        if graph is None:
            graph = P.pockets(4,edges)
        new = P.outside(graph,(p,q,r,s))
        if max(map(int.bit_count,new[:16]))>6 or max(map(int.bit_count,new[16:]))>5:
            continue
        assert P.triangle_free(new) and sum(map(int.bit_count,new)) == 2*(80-28-k)
        counts['degrees',k] += 1
        complete(new,k,counts)


def main():
    tables = P.local_tables()
    fixed = P.lookup(tables)
    counts = Counter()
    for limit in (79,80):
        cases = [g for g in combinations_with_replacement(range(5),3)
                 if sum(g)+g[2] <= 2*(limit-76)]
        for gaps in cases:
            P.join(tables,fixed,gaps,counts,limit,visit=visit)
        print('limit, cases, joins',limit,len(cases),counts['joins'],flush=True)
    print('pair edges, triangle passes, degree passes, cuts, rows, extensions')
    for k in range(4):
        data = tuple(counts[s,k] for s in ('triangles_ok','degrees','graphs','rows'))
        assert data == [(48668,48668,205,151700),(8314,8314,76,28650),
                        (950,950,0,0),(8,8,0,0)][k]
        print(k,*data,0)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--emit',type=Path)
    path = parser.parse_args().emit
    if not __debug__ or (path and (not path.is_absolute() or
            path.resolve().is_relative_to(Path(__file__).resolve().parents[3]))):
        parser.error('require assertions and an absolute path outside the checkout')
    records = path.open('x') if path else None
    try:
        main()
    finally:
        if records:
            records.close()
