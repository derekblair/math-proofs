"""External search and replay for table 192000 and the last cut page."""
import argparse
from collections import Counter
from contextlib import redirect_stdout
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from color102 import DIGEST, masks, rows, signature_at
from paint104 import INDEX, render
from stream100 import TABLES


def search(binary, g):
    ts = rows(g)
    xs = [signature_at(7, a, ts) for a, _ in ts]
    assert len(xs) <= 1024 and all(xs)
    graph = '\n'.join([str(len(xs)), *(format(m, f'0{len(xs)}b')[::-1] for m in masks(xs))])
    data = subprocess.check_output([binary], input=(graph+'\n').encode())
    stats = Counter()
    with redirect_stdout(io.StringIO()):
        render(json.loads(data), xs, 8, stats)
    return len(xs), data, stats


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('graphs', type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error('require assertions')
    assert sha256(args.graphs.read_bytes()).hexdigest() == DIGEST
    print('External only. 67.g', DIGEST)
    print('index rows nodes entries filter-tests pair-tests SHA-256(witness)')
    last = TABLES - TABLES % 24
    seen, total = [], Counter()
    with args.graphs.open() as f:
        for i, line in enumerate(f):
            if i != INDEX and i < last:
                continue
            n, data, stats = search(args.binary.resolve(), list(map(int, line.split())))
            print(i, n, stats['nodes'], stats['entries'], stats['filters'], stats['pairs'],
                  sha256(data).hexdigest(), flush=True)
            if i == INDEX:
                assert data == Path(__file__).with_name('paint104.json').read_bytes()
            else:
                seen.append(i)
                total.update(stats)
                total['rows'] += n
    assert seen == list(range(last, TABLES)) and len(seen) == 13
    print('page', last//24, 'tables', len(seen), dict(total))
