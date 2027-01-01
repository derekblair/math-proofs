"""Recreate the five isolated prerequisites and list the local import closure."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from focus103 import LEAN, bridge, contact, domination, endpoint, sparse

ROOTS = ['RamseyFour104', 'RamseyBlocks104', 'RamseyOrdinary104', 'RamseyOut100P25553']


def closure(folder):
    seen = set()

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = folder / (name + '.lean')
        if not src.exists():
            src = LEAN / src.name
        body = src.read_text()
        if re.search(r'\b(?:sorry|sorryAx|admit|native_decide)\b', body):
            raise ValueError(src)
        for dep in re.findall(r'^import MathProofs\.Erdos151\.(\w+)\s*$', body, re.M):
            yield from visit(dep)
        yield name

    for root in ROOTS:
        yield from visit(root)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--roots', nargs='+', default=ROOTS)
    args = parser.parse_args()
    folder, ROOTS = args.folder, args.roots
    if not __debug__ or not folder.is_absolute() or folder.resolve().is_relative_to(LEAN.parents[2]):
        parser.error('require assertions and an absolute scratch path outside checkout')
    for stem, source in [('Bridge', bridge), ('Domination', domination), ('Contact', contact),
                         ('Endpoint', endpoint), ('Sparse', sparse)]:
        path = folder / f'Ramsey{stem}103.lean'
        data = source().encode()
        with path.open('xb') as out:
            out.write(data)
        print(path.name, sha256(data).hexdigest(), file=sys.stderr)
    print(*closure(folder), sep='\n')
