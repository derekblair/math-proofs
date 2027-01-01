"""Run both selectors, then replay admitted programs. Use python3 -B."""
from collections import Counter
from math import comb
from random import Random

from check_cut_cover import blocks, compile_cover
from check_cut_guard import guard, replay
from check_cut_quotient import bipartite, compile_quotient
from check_cut_synth import factor


def select(raw, p, cap, stats):
    assert max(len(raw)+1, sum(map(len, raw))) <= cap
    H, over = guard(raw, cap, stats)
    a = factor(p, 2)+7
    b = factor(p+2, 2)+7
    if not over:
        code, k, _, m = compile_quotient(raw, p, stats)
        mode = 'original'
    else:
        H, over = guard([[i]+row for i, row in enumerate(raw)], cap, stats)
        if over:
            return 'miss', None
        code, k, m = compile_cover(raw, p, stats)
        mode = 'completed'
    assert m == H and k+1 <= len(code) <= cap*max(8+4*a, 8+2*(a+b))
    return mode, (code, k)


def main():
    rng, stats = Random(951825), Counter()
    for c in (1, 2, 4, 8):
        m = 13*c+1
        n = 3*m
        raw = [list(range(x+1, n)) for x in range(n)]
        cap = c*(comb(n, 2)+n+1)
        assert cap < m**3 <= comb(n, 3)
        assert guard(raw, cap, Counter()) == (comb(n, 3), True)
        assert guard([[i]+r for i, r in enumerate(raw)], cap, Counter()) == (comb(n+2, 3), True)
        assert select(raw, 3, cap, stats) == ('miss', None)
        assert stats['programs'] == 0 and stats['guards'] == stats['rejected']
    print('Increasing tournaments', dict(stats))
    stats.clear()
    for raw, policy in ((bipartite([(3, 3)]), 'original'),
                        (blocks([5]), 'completed'),
                        (blocks([2, 3, 2], {(0, 1), (1, 2)}), 'completed')):
        cap = max(len(raw)+1, sum(map(len, raw)))
        before = stats['guards']
        mode, image = select(raw, 3, cap, stats)
        assert mode == policy and stats['guards']-before == 1+(mode == 'completed')
        replay(raw, 3, *image, rng, stats)
    assert stats['direct'] and stats['indirect'] and stats['enough']
    assert stats['pins'] == stats['queries'] and stats['negative'] > 0
    print('Selected tapes through signed readback', dict(stats))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
