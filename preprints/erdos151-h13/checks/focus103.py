"""Write small standalone Lean replays outside the checkout.

These sources live in a separate build. In particular they redeclare selected
definitions from the full import chains and must never be imported alongside
those chains. Missing bounds and finite tests are explicit hypotheses. Read
the ordinary RamseyCopy100 emitted by stream100.py, including its final proof.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from endpoint103 import _read, _defs, LEAN, source as endpoint
from sparse103 import source as sparse
from stream100 import NS, OUTER, module


def replace(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def block(stem, start, stop='\n\n'):
    text = _read(stem)
    i = text.index(start)
    return text[i:text.index(stop, i)].rstrip()


def bridge():
    # Keep Copy67 and the arc equality proof. Use local deletion bounds in
    # place of the missing global 129-edge proof and multiplicity theorem.
    unique = block('Copy67Bridge', 'theorem Copy67.unique')
    unique = replace(unique, 'Copy67.unique', 'Copy67.unique_of_floors (floors : CutFloor103.Inputs)')
    unique = replace(unique, 'test.lower r out', 'test.lower_of_floors floors r out')
    tests = block('Copy67Bridge', 'theorem Copy67.of_tests')
    tests = replace(tests, 'Copy67.of_tests', 'Copy67.of_tests_and_floor (floor : ActiveCuts.Floor Point 8 34 129)')
    tests = replace(tests, '(fun h n => h.floor129 n)', 'floor')
    return '\n\n'.join([
        '''import MathProofs.Erdos151.RamseyMass103
import MathProofs.Erdos151.RamseyMap100
import MathProofs.Erdos151.RamseyActiveFloors

noncomputable section
open Finset
open scoped Classical
namespace Erdos151
variable {V : Type} [Fintype V]''',
        _defs('Cuts129', 'cut67'),
        _defs('Cuts130', 'cut68'),
        'namespace MarkSums',
        _defs('MarkWeights', 'Point', 'Label'),
        _defs('Floor129Limits', 'Cuts67'),
        _defs('Copy67Bridge', 'Copy67', 'Cuts68'),
        'open ActiveCuts.RowMasks.CutSearch',
        block('Copy67Bridge', 'theorem Copy67.of_cover'),
        tests,
        '''variable {lo hi : ℕ} {X : Point → Finset Point}

theorem Copy67.cuts_of_floor (test : Copy67) (r : ResidualGraph lo hi X)
    (floor : Cuts67 r.graph) (out : ¬ Contains34 X) : Cuts68 r.graph := by
  intro x d
  have := floor x d
  obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
  by_contra! small
  exact out (test r x ⟨d,by omega⟩)

theorem Copy67.lower_of_floors (test : Copy67) (floors : CutFloor103.Inputs)
    (r : ResidualGraph lo hi X) (out : ¬ Contains34 X) : 260 ≤ ∑ x, (X x).card := by
  obtain ⟨six,seven,eight⟩ := floors r out
  rw [← r.mass_eq]
  exact CutFloor103.mass260 r.thin34 six seven (test.cuts_of_floor r eight out)''',
        unique,
        'end MarkSums\nend Erdos151\n',
    ])


def copy(root):
    # Preserve the generated case analysis, making each of the ten Known
    # proofs and ten Each proofs a parameter, with a shared family per pair.
    original = root.read_text()
    body = original[original.index('theorem stages'):original.index('\nend '+NS)]
    args = []
    for q, c in OUTER:
        tag = f'{q}_{c}'
        prefix = 'Raw100.' if (q, c) in [(20, 46), (19, 39), (18, 32)] else ''
        for name in ['family', 'covered']:
            body = replace(body, prefix+name+tag, name+tag)
        args += [f'    (family{tag} : Family)',
                 f'    (covered{tag} : Known (Fin 34) 6 {q} {c} family{tag})',
                 f'    (via{q}e{c} : Each (Goal Settled 6 25 6 67 {24-q} {c}) family{tag})']
    body = replace(body, 'theorem stages :', 'theorem stagesOfBranches\n'+'\n'.join(args)+' :')
    body = replace(body, 'theorem copy67 :', '''theorem copy67OfStages
    (stages : Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer Settled) :''')
    return module(['RamseyBridge103'], body.rstrip())


def domination():
    return ('import MathProofs.Erdos151.RamseyCover\n\n' +
            block('Contact100', '/-! Independent domination', 'open Frozen') + '\n\n' +
            'end Contact100\nend Erdos151\n')


def contact():
    src = _read('Contact100')
    tail = src[src.index('open Frozen'):]
    tail = replace(tail, 'theorem of_copy67 ', 'theorem of_copy67_and_floors (floors : CutFloor103.Inputs)\n    ')
    tail = replace(tail, 'first.lower r out', 'first.lower_of_floors floors r out')
    return '\n\n'.join([
        '''import MathProofs.Erdos151.RamseyDomination103
import MathProofs.Erdos151.RamseyBridge103
import MathProofs.Erdos151.RamseyShortDual
import MathProofs.Erdos151.RamseyRemaining
import MathProofs.Erdos151.RamseyLinks

noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace Frozen''',
        _defs('ShortPockets', 'SevenCut'),
        _defs('PocketPairs', 'pairVertices', 'pairsWithin'),
        block('PocketPairs', 'structure PairShape'),
        _defs('PocketFifteen', 'others'),
        'namespace PocketSum',
        _defs('PocketSumGaps', 'score', 'gap'),
        _defs('PocketSumOrder', 'through79', 'through80', 'OrderedGaps'),
        'end PocketSum\nend Frozen\nopen Frozen Frozen.PocketSum',
        block('PocketSum', 'structure PocketBudget'),
        _defs('Pocket91Test', 'OutsideSevens', 'PocketContactTest'),
        'namespace Contact100',
        block('Contact100', 'variable {A : SimpleGraph V}'),
        tail,
    ])


def parity():
    return '''import MathProofs.Erdos151.RamseyParity103
import MathProofs.Erdos151.RamseySparse103

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit

/-- Only three further deletion bounds are needed on a 131-edge residual. -/
def At131Floors : Prop :=
  ∀ {X : Point → Finset Point} (r : ResidualGraph 131 131 X), ¬ Contains34 X →
    CutFloor103.At r.graph 4 200 ∧ CutFloor103.At r.graph 5 184 ∧
    CutFloor103.At r.graph 6 168

private theorem need131 {A : SimpleGraph Point} (h : Thin A univ 8)
    (m : mass A univ = 262) (four : CutFloor103.At A 4 200)
    (five : CutFloor103.At A 5 184) (six : CutFloor103.At A 6 168)
    (seven : Cuts76 A) (cuts : Cuts68 A)
    (no : ∀ x, ¬ cut68 A univ x) (x : Point) : 1 ≤ (∑ y ∈ neighborsIn A univ x, loss A y) ∧
      ((neighborsIn A univ x).card = 8 →
        2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y) := by
    have i := mem_univ x
    have size := dual_size (G := A) i
    rw [card_univ,Fintype.card_fin] at size
    have small := (edge_bounds 7 (by decide) (h.away i)).1
    rw [show cutoff 7 = 30 by decide] at small
    have := around h x
    have := h.mass_split i
    have := h.deg i
    rcases (show (neighborsIn A univ x).card = 4 ∨
        (neighborsIn A univ x).card = 5 ∨ (neighborsIn A univ x).card = 6 ∨
        (neighborsIn A univ x).card = 7 ∨ (neighborsIn A univ x).card = 8
        by omega) with d|d|d|d|d
    · have := four x d
      exact ⟨by omega,fun _ => by omega⟩
    · have := five x d
      exact ⟨by omega,fun _ => by omega⟩
    · have := six x d
      exact ⟨by omega,fun _ => by omega⟩
    · have := seven x d
      exact ⟨by omega,fun _ => by omega⟩
    have := cuts x d
    obtain ⟨_,even⟩ := mass_even A (dual A univ x)
    have ne : mass A (dual A univ x) ≠ 136 := fun e => no x ⟨d,e⟩
    exact ⟨by omega,fun _ => by omega⟩

theorem Endpoint99.reduce_of_floors (floors : At131Floors) (first : Copy67)
    (nextCut : Endpoint99.At131) (test : Endpoint117 131 Endpoint99.profiles) :
    Endpoint117 131 forty131 := by
  intro X r out L inv listed shape degree p budget seven old price sat upper floor charge contacts
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have cuts := first.cuts_of_floor r old out
  obtain ⟨four,five,six⟩ := floors r out
  have need := need131 r.thin34 m four five six seven cuts
    (fun x eq => out (nextCut r x eq))
  obtain ⟨none,few⟩ := Parity103.degrees r.thin34 m need
  have limit := Parity103.labels none few L degree.1
  exact test X r out L inv (List.mem_filter.mpr ⟨listed,decide_eq_true limit⟩)
    shape degree p budget seven old price sat upper floor charge contacts

theorem Endpoint100.reduce_of_floors (floors : At131Floors) (first : Copy67)
    (nextCut : Endpoint99.At131) (high : Endpoint100.Test Endpoint100.Upper)
    (low : Endpoint100.Test Endpoint100.Lower)
    (outside : Endpoint117 131 Endpoint100.other)
    (rest : Endpoint117 131 Endpoint100.remaining) : Endpoint117 131 forty131 :=
  Endpoint100.reduce_of_endpoint99 (Endpoint99.reduce_of_floors floors)
    first nextCut high low outside rest

end Erdos151.MarkSums
'''


def seed():
    # Keep the 9/7 proof used by Seed100Small without the unrelated 13/16
    # tables. Then take one complete declaration from every interval block.
    first = _read('PackLower').split('def mask13_16_0 :')[0]
    ns = 'Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts'
    yield 'Nine', first + 'end '+ns+'\n'
    yield 'SeedSmall', replace(_read('Seed100Small'), 'RamseyPackLower', 'RamseyNine103')
    yield 'SeedTables', replace(_read('Seed100Tables'), 'RamseySeed100Small', 'RamseySeedSmall103')
    intervals = []
    for i in range(10):
        src = _read(f'Seed100Block{i:04}')
        parts = src[:src.index('\nend ')].rstrip().split('\n\ntheorem ')
        header = replace(parts[0], 'RamseySeed100Tables', 'RamseySeedTables103')
        assert all(part.startswith(('partQ', 'proofQ')) for part in parts[1:])
        intervals.append(min(parts[1:], key=len))
    yield 'SeedBands', '\n\ntheorem '.join([header]+intervals)+'\n\nend '+ns+'.Local.Last.Seed100\n'


def main():
    if not __debug__:
        raise SystemExit('checks require assertions')
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('root', type=Path, help='default RamseyCopy100.lean from stream100.py')
    ap.add_argument('target', type=Path, help='existing private scratch directory')
    args = ap.parse_args()
    if not args.target.is_absolute() or args.target.resolve().is_relative_to(LEAN.parents[2]):
        ap.error('supply an absolute scratch path outside the checkout')
    for stem, text in [('Bridge', bridge()), ('Branches', copy(args.root)),
                       ('Domination', domination()), ('Contact', contact()), ('Endpoint', endpoint()),
                       ('Sparse', sparse()), ('Nineteen', parity()), *seed()]:
        path = args.target / f'Ramsey{stem}103.lean'
        assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern)\b', text)
        with path.open('xb') as f:
            f.write(text.encode())
        print(path.name, sha256(text.encode()).hexdigest())


if __name__ == '__main__':
    main()
