"""Supply every slope-five branch of 24/58 with its numbered inputs."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from floor127 import departures
from placements93 import small_inputs


def emit(path):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == 'd5af992819fa7122e23a9b7e5017682210dbd91dabc4191cd4adbc247436f799'
    floors = dict(enumerate([15,25,30,37,44,51,57,66], 16))
    pairs = sorted(departures(24, 58, 6, 5, 92, floors))
    assert len(pairs) == 8
    for (q,c), n in zip(pairs, (1,15,382,8652,11,417,10447,15), strict=True):
        if (q,c) == (18,33):
            cores = [tuple(map(int, line.split())) for line in data.splitlines()]
        else:
            cores = small_inputs(q,c)
        assert len(cores) == len(set(cores)) == n
        print(q, c, n)
        for g in cores:
            assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
            print(*g)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB marks107.py /path/to/1833.cores')
    emit(Path(sys.argv[1]))
