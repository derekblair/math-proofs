"""Combine the isolated four-test applications with the new coverage proofs."""

SOURCE = r"""import MathProofs.Erdos151.RamseyFour114
import MathProofs.Erdos151.RamseyJoined115
import MathProofs.Erdos151.RamseyPocketSupport115
import MathProofs.Erdos151.RamseyMinimum115
import MathProofs.Erdos151.RamseyReject115

noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace Forward115
set_option maxHeartbeats 2000000
open Envelope113 Roots114 Roots115 Parity103 Parity104 Catalog115
open ActiveCuts.RowMasks ActiveCuts.RowMasks.CutSearch

/-- The 25/69 pack search. The blocked rectangles give short certificates
for supplied packs. Any further failed subset test works as well. -/
def Accounted (G : SimpleGraph P) (Q : Finset P) (a : ℕ) :=
  ∃ g f, Layout G Q g f ∧ ∀ t, a ≤ 69+t → t ≤ 56 → ∀ xs ∈ packs g t,
    Misses115.Listed Misses115.blocks g xs ∨ respects g 7 xs = false ∨
      ∃ r ∈ highRecords, r.table = g ∧ r.pack = xs ∧ r.edges = 77+t

theorem local69 {G : SimpleGraph P} {Q : Finset P} {a : ℕ} (c : Accounted G Q a) :
    LocalAt highRecords G Q 69 a := by
  obtain ⟨g,f,r,test⟩ := c
  refine ⟨g,f,r,?_⟩
  intro t l u xs m
  rcases test t l u xs m with key|rest
  · exact .inl (Misses115.fails Misses115.checked key)
  exact rest

def remaining (G : SimpleGraph P) (k a : ℕ) :=
  (hard G k).filter fun v => ¬ Accounted G (dual G univ v) a

def Upper : Prop :=
  ∀ G : SimpleGraph P, Thin G univ 8 → CutFloor103.At G 8 138 →
    (mass G univ = 262 → CutFloor103.At G 7 152 → (∀ x, 6 ≤ deg G x) →
      (sixes G).card ≤ 2 → (12 < (roots G).card → AllCritical G) →
      (remaining G 2 123).card < 12 - 3*(sixes G).card) ∧
    (mass G univ = 264 → (∀ x, 7 ≤ deg G x) → (remaining G 1 124).card < 4)

variable {lo hi : ℕ} {X : P → Finset P}

theorem unresolved (test : Expanded) (r : ResidualGraph lo hi X)
    (out : ¬ Contains34 X) (l : 260 ≤ mass r.graph univ) (u : mass r.graph univ ≤ 264)
    (k a : ℕ) (budget : 2*(a+8) ≤ mass r.graph univ) :
    candidates r.graph k ⊆ remaining r.graph k a := by
  intro v i
  have root := (mem_filter.mp i).1
  have cr := essential test r r.thin34 l u out root
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨i,cr⟩,?_⟩
  intro done
  have hit := reached highChecked r.thin34 budget root (local69 done)
  have strict : absent thirty r.graph ⊂ roots r.graph :=
    ⟨filter_subset _ _,fun sub => (mem_filter.mp (sub root)).2 hit⟩
  exact out (copy_of_fewer r Roots114.checked (card_lt_card strict))

theorem first (test : Expanded) (upper : Upper) (r : ResidualGraph 131 131 X)
    (seven : CutFloor103.At r.graph 7 152) (eight : CutFloor103.At r.graph 8 138) :
    Contains34 X := by
  have m : mass r.graph univ = 262 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  obtain ⟨few,_,bound⟩ := two_rows r.thin34 m seven eight
  by_contra out
  have all := critical131 r.thin34 m seven eight
    (fun _ i => essential test r r.thin34 (by omega) (by omega) out i)
  have left := (upper r.graph r.thin34 eight).1 m seven (Roots115.minimum r.thin34 m seven eight) few all
  have right := card_le_card (unresolved test r out (by omega) (by omega) 2 123 (by omega))
  rw [exact_credit r.thin34 m seven eight] at bound
  omega

theorem second (test : Expanded) (upper : Upper) (r : ResidualGraph 132 132 X)
    (eight : CutFloor103.At r.graph 8 138) (low : ∀ x, 7 ≤ deg r.graph x)
    (four : Special114.Four69 r.graph) : Contains34 X := by
  have m : mass r.graph univ = 264 := r.mass_eq.trans (le_antisymm r.upper r.lower)
  by_contra out
  have left := (upper r.graph r.thin34 eight).2 m low
  have right := card_le_card (unresolved test r out (by omega) (by omega) 1 124 (by omega))
  rw [one_row r.thin34 m low] at right
  exact (not_lt_of_ge (show 4 ≤ (roots r.graph).card from four)) (lt_of_le_of_lt right left)

def Joins : Prop :=
  ∀ {V : Type} {G : SimpleGraph V} {S C P : Finset V}, Contact109.Cut G S C P →
    mass G S ≤ 160 → Pocket115.Restrictions G S C P → Pocket115.Support G S C P 3 →
    ∃ g ∈ Join115.pool Join115.batches Join115.survivors, ∃ f, Join115.Matrix G S g f

theorem contact (j : Joins) : PocketContactTest 258 := by
  refine Pocket115.contact ?_ PriceTree114.prices
  apply Join115.through
  intro V G S C P cut m cond
  exact j cut m cond (Pocket115.support cut 3)

end Forward115
namespace MarkSums
open Frozen Roots114 Forward115 Select113 Window94 ActiveCuts.RowMasks Placed112
open Parity104 (deg)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

theorem at131_115 (catalogue : Catalog113.Cover) (limits : Upper) :
    Endpoint117 131 forty131 := by
  have copies : Copies112 := copies113 (Catalog113.expand catalogue)
  intro Y r out M inv listed shape degree p budget cut old
  have eight : CutFloor103.At r.graph 8 138 := by
    intro x d
    have := old x d
    obtain ⟨_,even⟩ := mass_even r.graph (dual r.graph univ x)
    by_contra! small
    exact out (copies r x d (by omega))
  exact (out (Forward115.first (Catalog113.expand catalogue) limits r cut eight)).elim

theorem at132_115 (catalogue : Catalog113.Cover) (limits : Upper) :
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
    exact (out (Forward115.second (Catalog113.expand catalogue) limits r eight low four)).elim

theorem four115 (j : Joins) (small : Catalog115.Cover) (large : Upper) :
    PocketContactTest 258 ∧ Sparse94 ∧ Endpoint117 131 forty131 ∧ Endpoint117 132 only132 := by
  have cat := Catalog115.cover small
  exact ⟨Forward115.contact j, sparse113 (Catalog113.expand cat),
    at131_115 cat large, at132_115 cat large⟩

theorem unified115 (j : Joins) (tables : Catalog115.Unified) :
    PocketContactTest 258 ∧ Sparse94 ∧ Endpoint117 131 forty131 ∧ Endpoint117 132 only132 := by
  obtain ⟨c,u⟩ := Catalog115.both tables
  exact ⟨Forward115.contact j, sparse113 (Catalog113.expand c),
    at131_114 c u, at132_114 c u⟩

end MarkSums
end Erdos151
"""


def emit(folder):
    with (folder / 'RamseyFour115.lean').open('x') as out:
        out.write(SOURCE)
