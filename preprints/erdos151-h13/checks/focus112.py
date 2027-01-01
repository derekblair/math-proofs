"""Emit exact prerequisites for an isolated replay of the two endpoint counts.

Run only in private scratch. The selected definitions keep their original
names and must not be combined with the full chains. No earlier packet,
copy, interval, tight-floor or numbering certificate is assumed here.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint103 import LEAN, _defs
from focus103 import block


def emit(folder, name, deps, *items):
    imports = [f'import MathProofs.Erdos151.Ramsey{dep}' for dep in deps]
    body = '\n\n'.join(['\n'.join(imports), '''noncomputable section
open Finset
open scoped Classical
namespace Erdos151''', *items, 'end Erdos151\n'])
    with (folder / f'Ramsey{name}.lean').open('x') as out:
        out.write(body)


def sources(folder):
    emit(folder, 'Mass103', ['Links'], 'namespace CutFloor103',
         _defs('Mass103', 'At'), 'end CutFloor103')
    emit(folder, 'Window94', ['Links'], 'namespace Window94\nvariable {V : Type}',
         _defs('Window94', 'score', 'Minimum'), 'end Window94')
    emit(folder, 'Window111', ['Quiet111', 'Tie111'], _defs('FloorLift', 'SixFloor'),
         'namespace Quiet111\nopen Parity104 Window94\nvariable {A : SimpleGraph V} {x : V}',
         block('Window111', 'structure Extension', 'set_option maxRecDepth'),
         _defs('Window111', 'Exclude'), 'end Quiet111')
    variables = '''open Frozen
variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {x y z : Fin 34}'''
    emit(folder, 'Classes', ['Links'], variables, _defs('Classes', 'Frozen.inside'),
         block('Classes', 'theorem Frozen.mem_inside'))
    emit(folder, 'ShortDual', ['Links'], variables, block('ShortDual', 'theorem Frozen.Rows.row_ind'))
    emit(folder, 'FullPartners', ['Pairs', 'ShortDual'], variables,
         block('Names', 'theorem Frozen.Rows.duplicate'),
         block('Contact', 'theorem Frozen.Rows.full_contacts'),
         _defs('Contact', 'Frozen.offRow'),
         block('FullPartners', 'theorem Frozen.Rows.full_price', 'theorem Frozen.Rows.full_star'))


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit('usage: python3 -IB focus112.py /absolute/private/gen')
    target = Path(sys.argv[1])
    if not target.is_absolute() or target.resolve().is_relative_to(LEAN.parents[2]):
        raise SystemExit('use private scratch outside the checkout')
    target.mkdir(mode=0o700, exist_ok=True)
    sources(target)
