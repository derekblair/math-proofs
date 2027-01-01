"""Number the 19/41 cores for the tied sixes via the slope-seven minimum."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seeds95 import JOBS, branches, tables


def emit():
    generated = set()
    for job in [*JOBS[:3], (19, 41, 5, 7)]:
        parts = branches(*job)
        print(*job, len(parts))
        for q, c in parts:
            if (q, c) in generated:
                print(q, c, -1)
                continue
            data = list(tables(q, c))
            assert data and len(data) == len(set(data)), (q, c)
            print(q, c, len(data))
            for graph in data:
                assert len(graph) == q and sum(x.bit_count() for x in graph) == 2*c
                print(*graph)
            generated.add((q, c))
        assert job[:2] not in generated
        generated.add(job[:2])
    # restore94 --cores emits the single final input before touching the outer job.
    print(25, 68, 6, 10, 1)
    print(19, 41, -1)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB cores113.py')
    emit()
