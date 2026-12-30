"""Audit the first 128 outer inputs of each high branch, including ties.

Keep the input range fixed before any renumbering. The decision on a
particular table depends on all its roots, even when a different branch
would generate it outside that branch's first 128 inputs.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from reverse96 import roots

# Total inputs, lists, minimum lists, numbered tables, tables to test here.
SAMPLES = {
    (18, 33): (8652, 207409, 124730, 112674, 112651),
    (18, 34): (160573, 1404967, 19747, 18537, 18347),
    (19, 39): (10447, 2645561, 1254407, 1009472, 202503),
    (19, 40): (172534, 13454, 105, 92, 0),
}


def check(folder):
    for pair, (inputs, lists, minimum, number, retained) in SAMPLES.items():
        b = folder / ('%d%d-pre' % pair)
        q, c = pair
        assert b.with_suffix('.log').read_text().splitlines()[-3:] == [
            f'range 0 128 of {inputs}', f'25 {q} {c} 128 {lists} {minimum} {number}',
            f'25 total {number}']
        counts = Counter()
        previous = ()
        with b.with_suffix('.g').open('rb') as stream, b.with_suffix('.filtered').open('rb') as keep:
            for line in stream:
                cut = tuple(map(int, line.split()))
                assert len(cut) == 25 and previous < cut
                previous = cut
                ties = roots(cut)
                assert pair in ties
                if ties - SAMPLES.keys():
                    assert ties - SAMPLES.keys() <= {(17, 25), (17, 26), (20, 44)}
                    counts['earlier'] += 1
                elif min(ties) == pair:  # smaller input order means larger root degree
                    assert keep.readline() == line
                    counts['keep'] += 1
                else:
                    assert q == 19 and min(ties)[0] == 18
                    counts['other'] += 1
            assert not keep.read(1)
        assert sum(counts.values()) == number and counts['keep'] == retained
        print(pair, 'numbered', number, 'earlier', counts['earlier'],
              'other high', counts['other'], 'keep', retained, flush=True)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit(__doc__)
    check(Path(sys.argv[1]))
