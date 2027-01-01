"""Check the batch sizes, disjoint residue-class schedule and counters."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from batches113 import STREAMS

CASES = [('18',1), ('19',8), ('40',32), ('41',128), ('20',8)]
HEADER = 'q c cores maximal within lists minima candidates five pairs degrees quiet passed'


def count(path, case, parts):
    q,c,n,_ = STREAMS[case]
    head,*blocks = path.read_text().splitlines()
    assert head == HEADER and len(blocks)==parts
    total = [0]*11
    for i,line in enumerate(blocks):
        a,b,*values = map(int,line.split())
        assert len(values)==11 and min(values)>=0 and (a,b)==(q,c)
        cores, maximal, within, lists, minima, candidates, five, pairs, degrees, quiet, passed = values
        assert cores == len(range(i,n,parts))
        assert maximal >= within and lists >= minima >= candidates
        assert pairs >= degrees >= quiet >= passed
        assert passed == 0
        if case=='18':
            assert candidates==minima
        total = [u+v for u,v in zip(total,values,strict=True)]
    assert total[0]==n
    return [q,c,*total]


def main(folder):
    print(HEADER)
    rows = [count(folder/f'batch{case}', case, parts) for case,parts in CASES]
    for row in rows:
        print(*row)
    print('sum', *map(sum,zip(*(row[2:] for row in rows),strict=True)))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit('usage: python3 -IB totals113.py /path/to/batches')
    main(Path(sys.argv[1]))
