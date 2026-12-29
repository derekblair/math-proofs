"""Emit a single 25/68 branch and just its prerequisite restorations."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from seeds95 import JOBS, branches, tables


def emit(q, c):
    outer = JOBS[-1]
    assert (q, c) in branches(*outer)
    need = {(q, c)}
    stages = []
    for job in reversed(JOBS[:-1]):
        if job[:2] in need:
            stages.append(job)
            need.update(branches(*job))
    known = set()
    for job in [*reversed(stages), outer]:
        inputs = [(q, c)] if job == outer else branches(*job)
        print(*job, len(inputs))
        for pair in inputs:
            if pair in known:
                print(*pair, -1)
                continue
            data = list(tables(*pair))
            assert data and len(data) == len(set(data))
            print(*pair, len(data))
            for graph in data:
                assert len(graph) == pair[0] and sum(x.bit_count() for x in graph) == 2*pair[1]
                print(*graph)
            known.add(pair)
        assert job[:2] not in known
        known.add(job[:2])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('checks require assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int)
    parser.add_argument('edges', type=int)
    args = parser.parse_args()
    emit(args.order, args.edges)
