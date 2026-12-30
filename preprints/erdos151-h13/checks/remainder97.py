"""Remove two previously tested substreams from the ordered priority stream.

Usage: remainder97.py 1833.filtered 1833.low 1833-pre.filtered > 1833.rest
"""
from contextlib import ExitStack
import sys


def run(paths):
    total = first = second = both = rest = 0
    with ExitStack() as stack:
        source, low, sample = (stack.enter_context(open(p, 'rb')) for p in paths)
        left, right = low.readline(), sample.readline()
        for line in source:
            total += 1
            hit, old = line == left, line == right
            if hit:
                first += 1
                left = low.readline()
            if old:
                second += 1
                right = sample.readline()
            if hit and old:
                both += 1
            if not (hit or old):
                rest += 1
                sys.stdout.buffer.write(line)
        assert not left and not right
    assert total == rest + first + second - both
    assert (total, first, second) == (5222372, 257475, 112651)
    print('priority', total, 'low', first, 'previous', second, 'overlap', both,
          'remaining', rest, file=sys.stderr)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 4:
        raise SystemExit(__doc__)
    run(sys.argv[1:])
