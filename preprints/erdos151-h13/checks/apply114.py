"""Joint applications on the same isolated definitions as replay113."""

SOURCE = r"""import MathProofs.Erdos151.RamseyFour113
import MathProofs.Erdos151.RamseyPriced114
import MathProofs.Erdos151.RamseyPair114
import MathProofs.Erdos151.RamseyOctet114
import MathProofs.Erdos151.RamseyPocketAll114
import MathProofs.Erdos151.RamseySpecialAll114
import MathProofs.Erdos151.RamseyThirty114

noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open ActiveCuts.RowMasks PocketPrices110 PriceTree114 Placed112 Select113 Window94 Roots114
open Parity104 (deg)
open Frozen

theorem blocked114 : Special114.Blocked := by
  intro t m
  have i : (t.1,43,PriceTree114.shared) ∈ exceptions := List.mem_map.mpr ⟨t,m,rfl⟩
  obtain ⟨inside,each⟩ := allSpecial _ i
  have gap : (PriceTree114.shared.map Prod.snd).sum < 6*43 := by decide +kernel
  apply PocketPrices110.spoke (ps := PriceTree114.shared) (b := 43)
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true gap,List.all_eq_true.mpr fun p u => decide_eq_true (inside p u)⟩,
    List.all_eq_true.mpr fun z u => decide_eq_true (each z u)⟩

def PairCover : Prop :=
  ∀ {G : SimpleGraph Placed112.W} {S : Finset Placed112.W} {v}, Thin G S 8 →
    S.card = 33 → v ∈ S → (dual G S v).card = 25 → mass G (dual G S v) = 132 →
    Minimum G (dual G S v) 8 cuts66 → ∃ g ∈ Blanks114.pair, ∃ f, Layout G (dual G S v) g f

def OctetCover : Prop :=
  ∀ {G : SimpleGraph Placed112.W} {T M : Finset Placed112.W}, Thin G T 7 →
    T.card = 26 → mass G T = 152 → Minimum G T 10 cuts76 → M ⊆ T → M.card = 4 →
    Independent G M → ((T \ M).filter fun x => neighborsIn G M x = ∅).card = 2 →
    ∃ g ∈ Blanks114.octet, ∃ f, Layout G T g f

theorem placed114 (lo : PairCover) (hi : OctetCover) : Tests113 := by
  have floors : Select113.Floors := tight_six_floors
  constructor
  · intro G S M v h n i p size e
    obtain ⟨g,j,f,r⟩ := lo h n i size e (at66 ⟨floors.1,floors.2.1⟩ (h.away i) size e)
    have inc := p.incidence
    exact Blanks114.exclude r p (limit := 22) (by omega) (List.all_eq_true.mp Blanks114.pair_test g j)
  intro G S M v h n i p size e
  obtain ⟨g,j,f,r⟩ := hi (h.away i) size e (at76 floors (h.away i) size e)
    p.sub p.four p.independent p.blanks
  have inc := p.incidence
  exact Blanks114.exclude r p (limit := 24) (by omega) (List.all_eq_true.mp Blanks114.octet_test g j)

theorem original114 (pockets : Pocket113.Cover) (catalogue : Catalog113.Cover)
    (small : Cover76) (large : Pack113.Cover77)
    (lo : Marked 25 66 8 cuts66 []) (hi : Marked 26 76 10 cuts76 Trace113.records) :
    PocketContactTest 258 ∧ Sparse94 ∧ Endpoint117 131 forty131 ∧ Endpoint117 132 only132 :=
  four113 tight_six_floors pockets PriceTree114.prices catalogue small large lo hi

theorem four114 (pockets : Pocket113.Cover) (catalogue : Catalog113.Cover)
    (small : Cover76) (large : Pack113.Cover77) (lo : PairCover) (hi : OctetCover) :
    PocketContactTest 258 ∧ Sparse94 ∧ Endpoint117 131 forty131 ∧ Endpoint117 132 only132 := by
  have test := Catalog113.expand catalogue
  exact ⟨PriceTree114.contact pockets, sparse113 test,
    fromCovers113 tight_six_floors test small large, endpoint132_113 (placed114 lo hi)⟩

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem at131_114 (catalogue : Catalog113.Cover) (cover : Cover69) :
    Endpoint117 131 forty131 := by
  have copies : Copies112 := copies113 (Catalog113.expand catalogue)
  intro Y r out M inv listed shape degree p budget cut old
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  have eight : CutFloor103.At r.graph 8 138 := by
    intro x d
    have := old x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    exact out (copies r x d (by omega))
  have lower := twelve r.thin34 m cut eight
  have few := (cover r.graph r.thin34 eight).1 m cut
  exact (out (copy_of_fewer r Roots114.checked (lt_of_lt_of_le few lower))).elim

theorem at132_114 (catalogue : Catalog113.Cover) (cover : Cover69) :
    Endpoint117 132 only132 := by
  apply endpoint132_105
  intro Y r out M inv listed shape degree pairs budget seven old price39 sat upper floor charge contacts many
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    have m : mass r.graph univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
    obtain ⟨t,p,s⟩ := (show (blank M).card = 2 ∧ (once M).card = 24 ∧
        (∑ x, (M x).card) = 40 by simpa only [Prod.mk.injEq] using List.mem_singleton.mp listed)
    have paid := degree.2.2 (by omega)
    have small := Hot104.small t p s
    have low (x) : 7 ≤ deg r.graph x := by
      have size := small x
      have sum : deg r.graph x + max 1 (M x).card = 9 := paid x
      have bound : max 1 (M x).card ≤ 2 := max_le (by decide) size
      omega
    have eight (x) (d : deg r.graph x = 8) : 138 ≤ mass r.graph (dual r.graph univ x) := by
      have eq := Parity104.split r.thin34 x
      obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
      by_contra! below
      apply Special114.no68 catalogue blocked114 r out ok x d
      omega
    have four := Special114.four69 catalogue blocked114 r out ok many
    have few := (cover r.graph r.thin34 eight).2 m low
    exact (out (copy_of_fewer r Roots114.checked (lt_of_lt_of_le few four))).elim

theorem four69_114 (pockets : Pocket113.Cover) (catalogue : Catalog113.Cover)
    (cover : Cover69) :
    PocketContactTest 258 ∧ Sparse94 ∧ Endpoint117 131 forty131 ∧ Endpoint117 132 only132 :=
  ⟨PriceTree114.contact pockets, sparse113 (Catalog113.expand catalogue),
    at131_114 catalogue cover, at132_114 catalogue cover⟩

end Erdos151.MarkSums
"""


def emit(folder):
    with (folder / 'RamseyFour114.lean').open('x') as out:
        out.write(SOURCE)
