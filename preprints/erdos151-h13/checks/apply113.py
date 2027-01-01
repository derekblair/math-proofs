"""Isolated endpoint applications, retaining the original tests from apply112."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import apply112
from focus103 import replace


def marked():
    """The 26/75 exclusion is unnecessary once SixPairFloor is passed through."""
    _, body = apply112.marked().split('  let K : Label', 1)
    body = '  let K : Label' + body.split('  have := rule test.2.1 n', 1)[0]
    body = body.removesuffix('  have bonus : pairBonus M K = 1 := by simp [pairBonus,n,six]\n')
    assert body.endswith('  intro n\n')
    header = apply112.source().split('def Local132_112', 1)[1]
    premise, proof = header.split('set_option synthInstance.maxSize', 1)
    premise = replace(premise, 'PairFloors r.graph M →', 'PairFloors r.graph M → SixPairFloor r.graph M →')
    proof = replace(proof, 'endpoint132_112 (localCuts : Local132_112)',
                    'endpoint132_113 (test : Tests113)')
    proof = replace(proof, 'localCuts Y r M t p s ok all degree pairs',
                    'local113 test Y r M t p s ok all degree pairs floor')
    return '''import MathProofs.Erdos151.RamseyApply112
import MathProofs.Erdos151.RamseyPlaced112

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen LinkedRows110

def Tests113 : Prop := Placed112.Exclude 25 66 ∧ Placed112.Exclude 26 76

def Local132_113''' + premise + '''set_option synthInstance.maxSize 2048 in
theorem local113 (test : Tests113) : Local132_113 := by
  intro Y r M t p s ok h degree pairs floor a g b ne
''' + body + '''  have lo : 152 ≤ mass r.graph T + 2*(∑ x ∈ T, (M x).card) :=
    floor a b ne size n
  have := rule test.2 n
  omega

set_option synthInstance.maxSize''' + proof


def unmarked():
    """Reuse the 131 proof after the strengthened choice of a minimum."""
    proof = apply112.unmarked().split('theorem endpoint131_112', 1)[1]
    proof = replace(proof, 'FourSixes', 'FiveSixes')
    proof = replace(proof, 'impossible112', 'impossible113')
    return '''import MathProofs.Erdos151.RamseyUnmarked112
import MathProofs.Erdos151.RamseyFive113

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Parity104 (deg)
open Quiet111

set_option synthInstance.maxSize 2048 in
theorem endpoint131_113''' + proof


def combined():
    """Close the endpoint applications under graph coverage alone."""
    body = unmarked().split('  intro Y r out', 1)[1].split('  exact (impossible113', 1)[0]
    return '''import MathProofs.Erdos151.RamseyMarked113
import MathProofs.Erdos151.RamseyUnmarked113
import MathProofs.Erdos151.RamseyPack113
import MathProofs.Erdos151.RamseyExpand113

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open ActiveCuts.RowMasks Select113 Window94 Placed112
open Parity104 (deg)

def Marked (n e a : ℕ) (cuts : List (ℕ × ℕ)) (data : List (List ℕ × ℕ)) : Prop :=
  ∀ {G : SimpleGraph W} {T M : Finset W}, Thin G T 7 → T.card = n → mass G T = 2*e →
    Minimum G T a cuts → M ⊆ T → M.card = 4 → Independent G M →
    ((T \\ M).filter fun x => neighborsIn G M x = ∅).card = 2 →
    ∃ g mask f, (g,mask) ∈ data ∧ Layout G T g f ∧ Codes f g.length mask M

theorem placed113 (floors : Floors)
    (lo : Marked 25 66 8 cuts66 []) (hi : Marked 26 76 10 cuts76 Trace113.records) :
    Tests113 := by
  constructor
  · apply Placed112.exclude
    apply Trace113.low
    intro G T M h n e
    exact lo h n e (at66 ⟨floors.1,floors.2.1⟩ h n e)
  apply Placed112.exclude
  apply Trace113.high
  intro G T M h n e
  exact hi h n e (at76 floors h n e)

theorem fromMarks113 (floors : Floors)
    (lo : Marked 25 66 8 cuts66 []) (hi : Marked 26 76 10 cuts76 Trace113.records) :
    Endpoint117 132 only132 :=
  endpoint132_113 (placed113 floors lo hi)

def Cover76 : Prop :=
  ∀ {X : Point → Finset Point} (r : ResidualGraph 131 131 X) (v : Point),
    deg r.graph v = 7 → mass r.graph (dual r.graph univ v) = 152 →
    Minimum r.graph (dual r.graph univ v) 10 cuts76 → Strike113.Covered r.graph

theorem strike113 (floors : Floors) (cover : Cover76) : Strike108 := by
  intro X r v d m
  have n := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin] at n
  unfold Parity104.deg at d
  have least := at76 floors (r.thin34.away (mem_univ v)) (by omega) m
  exact Strike113.hit r.thin34 (r.mass_eq.trans (le_antisymm r.upper r.lower)) (cover r v d m least)

theorem copies113 (test : Envelope113.Expanded) : Copies112 := by
  intro Y r v d cut
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  exact Envelope113.at_cut test r r.thin34 (by omega) (by omega) d cut

set_option synthInstance.maxSize 2048 in
theorem fromCovers113 (floors : Floors) (test : Envelope113.Expanded) (small : Cover76)
    (large : Pack113.Cover77) : Endpoint117 131 forty131 := by
  have copies : Copies112 := copies113 test
  have strike := strike113 floors small
  intro Y r out''' + body + '''  exact (Pack113.impossible r.thin34 m low need floors large).elim

end Erdos151.MarkSums
'''


def sparse():
    """Preserve Sparse94 and its restrictions. Only cut multiplicity enters the proof."""
    from endpoint103 import _defs
    from focus103 import block
    import sparse103
    defs = sparse103.source().split('namespace Erdos151', 1)[1].split('def Sparse130 ', 1)[0]
    return '\n\n'.join(['''import MathProofs.Erdos151.RamseyUnmarked112
import MathProofs.Erdos151.RamseyExpand113

noncomputable section
open Finset
open scoped Classical
namespace Erdos151
section
variable {V : Type}''',
        _defs('Cuts129', 'cut67'), 'end', _defs('Classes', 'Frozen.cls'),
        'namespace Window94', _defs('Window94', 'outer'), 'end Window94',
        block('Cuts104', 'namespace Erdos151.CutFloor104', 'def Test67').replace(
            'namespace Erdos151.CutFloor104', 'namespace CutFloor104'), 'end CutFloor104',
        defs.strip(),
        '''set_option synthInstance.maxSize 2048 in
theorem sparse113 (test : Envelope113.Expanded) : Sparse94 := by
  intro X r out L _ _ _ _ seven old _ _ _ _ _ _ census
  have low : 258 ≤ ∑ x, (X x).card := r.lower
  have hi : (∑ x, (X x).card) ≤ 260 := r.upper
  obtain ⟨k,even⟩ := mass_even r.graph univ
  have twice : (∑ x, (X x).card) = 2*k := r.mass_eq.symm.trans even
  have m := r.mass_eq
  have bad (v : Point) (d : (neighborsIn r.graph univ v).card = 8)
      (cut : mass r.graph (dual r.graph univ v) = 134 ∨
        mass r.graph (dual r.graph univ v) = 136) : False :=
    out (Envelope113.at_cut test r r.thin34 (by omega) (by omega) d cut)
  by_cases eq : (∑ x, (X x).card) = 258
  · have many := (census eq).1.1
    obtain ⟨x,i⟩ := card_pos.mp
      (show 0 < (univ.filter (cut67 r.graph univ)).card by omega)
    obtain ⟨d,c⟩ := (mem_filter.mp i).2
    exact (bad x d (.inl c)).elim
  have eight : CutFloor103.At r.graph 8 136 := by
    intro v d
    obtain ⟨_,e⟩ := mass_even r.graph (dual r.graph univ v)
    have := old v d
    by_contra! small
    exact bad v d (.inl (by omega))
  have many := CutFloor104.many r.thin34 (by omega) seven eight
  obtain ⟨x,i⟩ := card_pos.mp
    (show 0 < (univ.filter (CutFloor104.tight68 r.graph)).card by omega)
  obtain ⟨d,c⟩ := (mem_filter.mp i).2
  exact (bad x d (.inr c)).elim

end MarkSums
end Erdos151
'''])


def four():
    return '''import MathProofs.Erdos151.RamseyCatalog113
import MathProofs.Erdos151.RamseyPocket113
import MathProofs.Erdos151.RamseySparse113
import MathProofs.Erdos151.RamseyCombined113

namespace Erdos151.MarkSums
open Select113

theorem four113 (floors : Floors) (pockets : Pocket113.Cover) (prices : Pocket113.Prices)
    (catalogue : Catalog113.Cover) (small : Cover76) (large : Pack113.Cover77)
    (lo : Marked 25 66 8 cuts66 []) (hi : Marked 26 76 10 cuts76 Trace113.records) :
    PocketContactTest 258 ∧ Sparse94 ∧ Endpoint117 131 forty131 ∧ Endpoint117 132 only132 := by
  have test : Envelope113.Expanded := Catalog113.expand catalogue
  exact ⟨Pocket113.contact pockets prices, sparse113 test,
    fromCovers113 floors test small large, fromMarks113 floors lo hi⟩

end Erdos151.MarkSums
'''


def emit(folder):
    for stem, fn in [('Marked', marked), ('Unmarked', unmarked),
                     ('Combined', combined), ('Sparse', sparse), ('Four', four)]:
        with (folder / f'Ramsey{stem}113.lean').open('x') as out:
            out.write(fn())
