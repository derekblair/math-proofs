"""Separate the previously sampled tables before the 19/39 spoke search."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from full94 import digest


def run(full, sample):
    assert digest(full) == '0a25a9dcc03b17a9a3646b543ce488d8d442ccb8966b0793038bacb55fc1e4ca'
    assert digest(sample) == 'c95de82865ec0c6926dc6289f8386406aa458ea749aaa1775b026bf9366d94ff'
    old = new = 0
    with open(full, 'rb') as tables, open(sample, 'rb') as prefix:
        match = prefix.readline()
        for line in tables:
            if line == match:
                old += 1
                match = prefix.readline()
            else:
                sys.stdout.buffer.write(line)
                new += 1
        assert not match and (old, new) == (202503, 894901)
    print('already sampled', old, 'remaining', new, file=sys.stderr)


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit('use split99.py full sample > remainder')
    run(*sys.argv[1:])
