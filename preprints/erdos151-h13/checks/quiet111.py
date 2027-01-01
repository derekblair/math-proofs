"""Selected slope-ten branches for 26/77 under the cap-six floors."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut83 import inputs
from placements93 import small_inputs

BATCH = [(18,30,1),(18,31,15),(19,37,11),(21,51,4),(20,44,15),
         (18,32,382),(19,38,417),(20,45,479)]


def emit(batch):
    for q,c,n in batch:
        d = 25-q
        assert 26*(2*c+2*d*d-10*d) <= 16*154
        data = small_inputs(q,c) if q < 21 else inputs(q,c).values()
        assert len(data) == len(set(data)) == n
        print(q,c,n)
        for g in data:
            assert len(g) == q and sum(x.bit_count() for x in g) == 2*c
            print(*g)
        sys.stdout.flush()


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--quick'], ['--direct']):
        raise SystemExit('usage: python3 -IB quiet111.py [--quick|--direct]')
    emit(BATCH[:2] if sys.argv[1:] == ['--direct'] else BATCH[:5] if sys.argv[1:] else BATCH)
