"""Check a partial colouring and emit its proof on ordinary table 192000."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cut104 import emit, prepare

INDEX = 192000


def render(node, xs, k, stats):
    labels, exceptional, children = node
    assert k > 0 and len(labels) == len(xs) and all(0 <= c < k for c in labels)
    assert exceptional == [i for i, c in enumerate(labels) if c == k-1]
    assert len(exceptional) == len(children)
    stats.update(nodes=1, entries=len(xs), filters=len(exceptional)*len(xs))
    for c in range(k-1):
        group = [x for x, col in zip(xs, labels) if col == c]
        assert all(a & b for a, b in combinations(group, 2))
        stats['pairs'] += len(group)*(len(group)-1)//2
    print('size', len(xs), 'target', k, 'classes', [labels.count(c) for c in range(k-1)],
          'exceptions', exceptional)
    branches = []
    for i, child in zip(exceptional, children):
        part = [x for x in xs if not (xs[i] & x)]
        proof = render(child, part, k-1, stats)
        branches.append(f'({xs[i]}, {proof})')
    return '.node [' + ','.join(map(str, labels)) + '] [' + ',\n'.join(branches) + ']'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graphs', type=Path, help='path to 67.g')
    parser.add_argument('folder', type=Path, help='existing private scratch directory')
    args = parser.parse_args()
    xs, _, tail = prepare(args.graphs, args.folder, INDEX)
    data = Path(__file__).with_suffix('.json').read_bytes()
    print('paint104.json', sha256(data).hexdigest())
    stats = Counter()
    tree = render(json.loads(data), xs, 8, stats)
    print(dict(stats))
    _, cut = tail.split('  decide +kernel\n\n')
    original = f'Color103.spokeCheck_of_lists sigs{INDEX} check{INDEX}'
    assert cut.count(original) == 1
    cut = cut.replace(original, f'Paint104.spoke sigs{INDEX} nonzero{INDEX} paint{INDEX}')
    emit(args.folder, 'RamseyOrdinary104', ['RamseyRows104', 'RamseyPaint104'], f"""def tree{INDEX} : Paint104.Tree :=
  {tree}

theorem nonzero{INDEX} : sig{INDEX}.all (fun x => x != 0) = true := by
  decide +kernel

theorem paint{INDEX} : Paint104.check 8 sig{INDEX} tree{INDEX} = true := by
  decide +kernel

{cut}""")
