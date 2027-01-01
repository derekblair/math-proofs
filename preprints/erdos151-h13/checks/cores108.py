"""Stream the ten branches at 26/76, using the existing 19/40 numbering."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor127 import departures
from placements93 import small_inputs


def emit(path):
    assert sha256(path.read_bytes()).hexdigest() == 'b1c4865b704ce8ddcf8eb7f7fbb4ac44de757633a1a7a6a88cc86496ececc07a'
    floors = dict(enumerate([30,37,44,51,57,66],18))
    pairs = sorted(departures(26,76,6,10,94,floors))
    for (q,c), n in zip(pairs, (1,15,382,11,417,10447,172534,15,479,10119), strict=True):
        print(q,c,n)
        if (q,c) == (19,40):
            count = 0
            with path.open() as f:
                for line in f:
                    print(line, end='')
                    count += 1
            assert count == n
        else:
            cores = small_inputs(q,c)
            assert len(cores) == len(set(cores)) == n
            for g in cores:
                assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
                print(*g)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB cores108.py /path/to/1940.cores')
    emit(Path(sys.argv[1]))
