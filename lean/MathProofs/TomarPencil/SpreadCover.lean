import MathProofs.TomarPencil.Completion
import MathProofs.TomarPencil.ExactCover
import Mathlib.Data.Finset.Powerset

/-! Generate possible free spreads solely from six-row subsets. Each
candidate covers the pairs of different blocks it contains. The fixed
spreads on the distinguished column use up their pairs before the search. -/
namespace TomarPencil.TD
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}

def pairsOf (R : Finset L) := (R ×ˢ R).filter fun e => e.1 ≠ e.2

theorem pair_iff {R : Finset L} {l m} : (l,m) ∈ pairsOf R ↔ l ∈ R ∧ m ∈ R ∧ l ≠ m := by
  simp only [pairsOf,mem_filter,mem_product,and_assoc]

namespace Skeleton
variable (S : T.Skeleton)

/-- Both orders are included, avoiding an arbitrary order on line names. -/
def fixedAt (x : P) := insert S.axis (T.rows.filter fun l => x ∈ T.symbols l)

def targets :=
  ((S.lines ×ˢ S.lines).filter fun e => Disjoint (S.block e.1) (S.block e.2)) \
    S.extra.biUnion fun x => pairsOf (S.fixedAt x)

def candidates :=
  (T.rows.powersetCard 6).filter fun R =>
    (S.complete R).card = 10 ∧ pairsOf (S.complete R) ⊆ S.targets

def pool := S.candidates.image fun R => pairsOf (S.complete R)

def search (pivot : ExactCover.Pivot (L × L)) :=
  ExactCover.solve S.pool (fun _ => 0) pivot 108 S.targets

end Skeleton

namespace Extension
variable (E : T.Extension) {x : P} {l m : L}

theorem free_count : (E.indices \ E.extra).card = 108 := by
  rw [card_sdiff_of_subset E.external,E.number,T.nine _ E.column]

theorem hits (hx : x ∈ E.indices \ E.extra) : pairsOf (E.spread x) ⊆ E.targets := by
  obtain ⟨i,n⟩ := mem_sdiff.mp hx
  rintro ⟨l,m⟩ h
  obtain ⟨hl,hm,ne⟩ := pair_iff.mp h
  have sub := (E.size _ i).2
  have d := E.disjoint i hl hm ne
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨sub hl,sub hm⟩,d⟩,?_⟩
  intro k
  obtain ⟨y,hy,t⟩ := mem_biUnion.mp k
  have eq : E.fixedAt y = E.spread y := (E.fixed _ hy).symm
  rw [eq,pair_iff] at t
  have e := (E.pairs _ (sub hl) _ (sub hm) d).unique ⟨i,hl,hm⟩ ⟨E.external hy,t.1,t.2.1⟩
  exact n (e.symm ▸ hy)

theorem candidate (hx : x ∈ E.indices \ E.extra) : E.six x ∈ E.candidates := by
  obtain ⟨i,n⟩ := mem_sdiff.mp hx
  apply mem_filter.mpr
  rw [E.determined i n]
  exact ⟨mem_powersetCard.mpr ⟨inter_subset_right,(E.remaining _ i n).2⟩,
    (E.size _ i).1,E.hits hx⟩

theorem cover (h : (l,m) ∈ E.targets) :
    ∃! x, x ∈ E.indices \ E.extra ∧ (l,m) ∈ pairsOf (E.spread x) := by
  obtain ⟨s,t⟩ := mem_sdiff.mp h
  obtain ⟨u,d⟩ := mem_filter.mp s
  obtain ⟨hl,hm⟩ := mem_product.mp u
  change Disjoint (E.block l) (E.block m) at d
  have ne : l ≠ m := by
    rintro rfl
    have k := (E.four _ hl).1
    rw [disjoint_self.mp d] at k
    contradiction
  obtain ⟨x,⟨i,a,b⟩,w⟩ := E.pairs _ hl _ hm d
  have hit := pair_iff.mpr (show l ∈ E.spread x ∧ m ∈ E.spread x ∧ l ≠ m from ⟨a,b,ne⟩)
  have n : x ∉ E.extra := by
    intro j
    have eq : E.fixedAt x = E.spread x := (E.fixed _ j).symm
    exact t (mem_biUnion.mpr ⟨x,j,eq.symm ▸ hit⟩)
  refine ⟨x,⟨mem_sdiff.mpr ⟨i,n⟩,hit⟩,?_⟩
  rintro y ⟨hy,k⟩
  rw [pair_iff] at k
  exact w _ ⟨(mem_sdiff.mp hy).1,k.1,k.2.1⟩

theorem search_nonempty (pivot : ExactCover.Pivot (L × L)) :
    (E.search pivot).Nonempty := by
  obtain ⟨m,hm,_⟩ := ExactCover.exhaustive E.pool (fun _ => 0) pivot
    (fun x => pairsOf (E.spread x)) (fun _ => True) (S := E.targets)
    (le_of_eq E.free_count) (by
      intro x hx
      exact ⟨mem_image.mpr ⟨E.six x,E.candidate hx,
        congrArg pairsOf (E.determined (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)⟩,
        E.hits hx,fun _ _ => trivial⟩)
    (by rintro ⟨l,n⟩ t; exact E.cover t)
  exact ⟨m,hm⟩

end Extension
end TomarPencil.TD
