"""Check caps on the guarded synthesis using arithmetic inputs only.

The variables model the order size n, residual profile count s, optimum k,
guide palette K and requested cap j. They need not arise on real orders.
"""

from collections import Counter

from jump_local_supports_replay import guard


def compare():
    stats = Counter()
    for n in (*range(33), 63, 64, 127, 128):
        for s in range(n + 1):
            for degree in range(4):
                for upper in range(1, 10):
                    accept = guard(n, s, upper, degree)
                    for k in range(1, upper + 1):
                        chosen = k if accept else upper
                        for j in range(k, 10):
                            # Compare halving against the untruncated inequality.
                            enough = (1 << s) <= (1 << ((j+1)**2)) * (n+1)**degree
                            if upper <= j:
                                stats['guide sufficient'] += 1
                            elif enough:
                                assert accept
                                stats['exact branch forced'] += 1
                            elif chosen <= j:
                                stats['cap met outside guarantee'] += 1
                            else:
                                stats['cap missed'] += 1
                            assert (chosen <= j) == (upper <= j or accept)
                            if upper <= j or enough:
                                assert chosen <= j
    assert len(stats) == 4
    return stats


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    results = compare()
    print(sum(results.values()), 'cap trials', dict(sorted(results.items())))
