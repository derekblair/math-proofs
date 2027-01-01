"""Measure the grouped account on the seven interleaved files.

Run with python3 -B. Keep the final root rescan of each directed
factor as a separate merge depth. Reuse the Section 596 instrumentation
for the trees, physical sorts, playback and signed answers.
"""
from collections import Counter
from functools import lru_cache
from unittest.mock import patch

import check_cut_bank_reserve as reserve
import check_cut_bit_steps as steps
import check_cut_word_pivot as arithmetic
from check_cut_bit_steps import STATE
from check_cut_pivot import rank
from check_rank_scale import scale


def check():
    totals = Counter()
    original_factor = steps.counted_factor
    original_traversal = steps.counted_independent

    def factor(g, s, t, q, stats):
        answer = original_factor(g, s, t, q, stats)
        rec = STATE['records'][-1]
        r = max(1, rank([list(g.row(x)) for x in s], list(t)))
        assert rec['d'] <= r
        i = STATE['halves'][(s.start, s.stop)]
        j = max(0, g.n-1).bit_length()+1
        STATE['levels'].setdefault((i, j), []).append((rec, r, s.start, s.stop))
        totals.update(rescans=1)
        return answer

    def traversal(g, t, p, blocks, weights, stats):
        before = STATE['steps']['moves']
        start = len(STATE['records'])
        answer = original_traversal(g, t, p, blocks, weights, stats)
        groups = STATE['levels']
        n, e = g.n, STATE['e']
        H = max(0, n-1).bit_length()+2
        L = 2+(n+e+1).bit_length()+(2).bit_length()
        r = max((rank for group in groups.values() for _, rank, _, _ in group), default=1)
        Q = e*r+(n+1)*scale(r, p)
        assert H <= L and max(n+1, e, r*e, r*r*n) <= Q
        moves = columns = 0
        observed = []
        for (i, j), group in groups.items():
            assert 0 <= i < H and 0 <= j < H and len(group) <= n
            observed.extend(id(rec) for rec, _, _, _ in group)
            pairs = [(rec['d'], rec['hits']) for rec, _, _, _ in group]
            assert sum(a for a, _ in pairs) <= n and all(a <= 2*r for a, _ in pairs)
            assert sum(m for _, m in pairs) <= e
            work = sum(1+a*m+a**3 for a, m in pairs)
            traffic = sum(2*m*max(0, m-1).bit_length() for _, m in pairs)
            assert work <= 7*Q and traffic <= 2*Q*L
            moves += traffic
            columns += work
        assert sorted(observed) == sorted(map(id, STATE['records'][start:]))
        assert moves == STATE['steps']['moves']-before
        assert moves+columns <= 9*Q*L**3
        totals.update(calls=1, groups=len(groups), batches=len(observed),
                      moves=moves, column_allowance=columns)
        return answer

    with patch.object(steps, 'counted_factor', factor), \
            patch.object(steps, 'counted_independent', traversal), \
            patch.object(reserve, 'adc', lru_cache(maxsize=262144)(reserve.adc)), \
            patch.object(arithmetic, 'adc', lru_cache(maxsize=262144)(arithmetic.adc)):
        steps.check()
    assert totals['rescans'] and totals['moves']
    print('bit_groups', dict(sorted(totals.items())))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()
