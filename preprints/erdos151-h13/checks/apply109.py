"""Isolate the contact reduction, retaining exactly the pocket definitions."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from focus103 import block, replace
from endpoint103 import _read, _defs

HEAD = """import MathProofs.Erdos151.RamseyShort108
import MathProofs.Erdos151.RamseyPairs109"""

POCKET = """namespace Erdos151.Frozen.PocketSum
variable {A : SimpleGraph (Fin 34)} {B : Finset (Fin 34)} {z x : Fin 34}"""


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -IB apply109.py')
    body = replace(_read('Contact109'), 'import MathProofs.Erdos151.RamseyPocket91Test', HEAD)
    pieces = [POCKET, _defs('PocketSumSets', 'privatePart'),
              block('PocketSumSets', 'theorem centers_only'),
              block('PocketSumSets', 'theorem one_center'),
              'end Erdos151.Frozen.PocketSum', 'namespace Erdos151.Contact109']
    print(replace(body, 'namespace Erdos151.Contact109', '\n\n'.join(pieces)), end='')
