"""Input stream for the 26/77 restoration. Offsets are zero-based."""
import argparse
from hashlib import sha256
from io import StringIO
from contextlib import redirect_stdout
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from quiet111 import emit

# Digests on rows only for restore94, including the header for quiet111.
STREAMS = {
    '18': (18, 33, 8652, 'd5af992819fa7122e23a9b7e5017682210dbd91dabc4191cd4adbc247436f799'),
    '19': (19, 39, 10447, '1e6b7c863c7a404c614c4175016f0e7d88b1231d93b1f006734a85933c7adefc'),
    '20': (20, 46, 10119, '41a3e0c7c81373397542ca185babfd18ecdf84b798edbc6126a02d04e5ec382b'),
    '40': (19, 40, 172534, 'b1c4865b704ce8ddcf8eb7f7fbb4ac44de757633a1a7a6a88cc86496ececc07a'),
    '41': (19, 41, 1990118, '04718701a9aa77a6bebdca53d331c94007d7c2b6ec5bf735d707bf7d8e53f9a0'),
}


def load(case, path=None):
    q, c, n, digest = STREAMS[case]
    if case in ('18', '40', '41'):
        data = path.read_bytes()
        rows = data.decode('ascii').splitlines()
    else:
        out = StringIO()
        with redirect_stdout(out):
            emit([(q, c, n)])
        data = out.getvalue().encode('ascii')
        header, *rows = out.getvalue().splitlines()
        assert header == f'{q} {c} {n}'
    assert sha256(data).hexdigest() == digest
    assert n == len(rows) == len(set(rows))
    return rows


def block(case, rows):
    q, c, _, _ = STREAMS[case]
    assert rows
    print(q, c, len(rows))
    print(*rows, sep='\n', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=['controls', *STREAMS])
    parser.add_argument('cores', type=Path, nargs='?', help='raw output of restore94 --cores')
    parser.add_argument('--parts', type=int, default=1)
    parser.add_argument('--offset', type=int)
    args = parser.parse_args()
    if (args.case in ('18', '40', '41', 'controls')) != bool(args.cores):
        parser.error('supply a core file for 18, 40, 41 or controls only')
    assert args.parts > 0
    if args.case == 'controls':
        assert args.parts == 1 and args.offset is None
        emit([(18, 30, 1), (18, 31, 15)])
        for case in ('19', '20'):
            rows = load(case)
            block(case, rows[::len(rows)//80][:80])
        rows = load('18', args.cores)
        for i in (0, 64, 128, 192):
            block('18', rows[i::256])
    else:
        rows = load(args.case, args.cores)
        assert args.parts <= len(rows)
        offsets = range(args.parts) if args.offset is None else [args.offset]
        for i in offsets:
            assert 0 <= i < args.parts
            block(args.case, rows[i::args.parts])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('keep assertions enabled')
    main()
