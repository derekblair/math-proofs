"""Complete the isolated tranche 113 imports for Erdos151.tight_six_floors.

Call emit after replay113.prepare. Use the checkout's RamseyTightFloors,
including the four empty searches and all the numbering certificates.
Only imports change except for splitting off the already emitted missed lemma.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint103 import _defs, _read
from focus103 import block, replace


def sources():
    # The short contact replay already has the first lemma of CutComplete.
    # The rest needs the search as well as the imported lemma.
    missing = block('CutComplete', 'theorem missed', 'def Encoded')
    yield 'Complete114', ('import MathProofs.Erdos151.RamseyCutComplete\n' +
                          replace(_read('CutComplete'), missing + '\n\n', ''))
    # The proof about three clusters also uses Independent.insert_with.
    yield 'Square', 'import MathProofs.Erdos151.RamseyPrivate\n' + _read('Square')
    # All three skipped chains concern other applications of these results.
    # Density supplies mass_erase for Fifty, and Window111 supplies SixFloor.
    for name, old, new in [
        ('CutNumbering', 'CutComplete', 'Complete114'),
        ('Descent', 'Inventory', 'Density'),
        ('Fifty', 'SecondCut', 'FortyThreeEdges'),
        ('DualCuts', 'FloorLift', 'Window111'),
    ]:
        yield name, replace(_read(name), 'import MathProofs.Erdos151.Ramsey' + old + '\n',
                            'import MathProofs.Erdos151.Ramsey' + new + '\n')


def emit(folder):
    if block('CutComplete', 'theorem missed', 'def Encoded') not in (
            folder / 'RamseyCutComplete.lean').read_text():
        raise ValueError('expected the isolated missed lemma')
    if _defs('FloorLift', 'SixFloor') not in (folder / 'RamseyWindow111.lean').read_text():
        raise ValueError('expected the isolated SixFloor definition')
    for stem, text in sources():
        with (folder / f'Ramsey{stem}.lean').open('x') as out:
            out.write(text)
