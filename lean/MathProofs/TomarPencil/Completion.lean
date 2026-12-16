import MathProofs.TomarPencil.Missing

/-! Deterministic completion of the six rows in a free spread. The
construction uses only the block design, before any spreads are chosen. -/
namespace TomarPencil.TD
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
variable {x y : P} {U : Finset P} {l m : L}

def Skeleton.complete (S : T.Skeleton) (R : Finset L) :=
  R ∪ S.lines.filter fun l => l ≠ S.axis ∧ l ∉ T.rows ∧ Disjoint (S.block l) (R.biUnion S.block)

namespace Extension
variable (E : T.Extension)

theorem avoids (hx : x ∈ E.indices) (hl : l ∈ E.spread x) (nl : l ∉ T.rows) :
    Disjoint (E.block l) ((E.six x).biUnion E.block) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨m,hm,t⟩ := mem_biUnion.mp b
  obtain ⟨h,r⟩ := mem_inter.mp hm
  exact disjoint_left.mp (E.disjoint hx hl h (by rintro rfl; contradiction)) a t

theorem unused_eq (hx : x ∈ E.indices) (nx : x ∉ E.extra)
    (hu : U ∈ T.columns) (nu : U ≠ E.extra)
    (hl : l ∈ E.lines) (ne : l ≠ E.axis) (nl : l ∉ T.rows)
    (dis : Disjoint (E.block l) ((E.six x).biUnion E.block))
    (b : y ∈ E.block l) (a : y ∈ U) :
    E.block l ∩ U = E.unused (E.six x) U := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨i,j⟩ := mem_inter.mp hz
    exact mem_sdiff.mpr ⟨j,disjoint_left.mp dis i⟩
  rw [E.missing_three hx nx hu nu,E.toSkeleton.triple hl ne nl hu nu b a]

theorem determined (hx : x ∈ E.indices) (nx : x ∉ E.extra) :
    E.complete (E.six x) = E.spread x := by
  obtain ⟨na,_⟩ := E.remaining _ hx nx
  have sub := (E.size _ hx).2
  ext l
  rw [Skeleton.complete,mem_union,mem_filter]
  refine ⟨?_,fun hl => ?_⟩
  · rintro (hl | ⟨hl,ne,nl,d⟩)
    · exact (mem_inter.mp hl).1
    have s := card_sdiff_add_card_inter (E.block l) (E.block E.axis)
    rw [E.toSkeleton.meets hl ne nl,(E.four _ hl).1] at s
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (E.block l \ E.block E.axis).card by omega)
    obtain ⟨b,w⟩ := mem_sdiff.mp hy
    have k := (E.four _ hl).2 b
    obtain ⟨U,hu,nu,a⟩ := E.toSkeleton.column_of (mem_sdiff.mpr ⟨k,w⟩)
    obtain ⟨m,⟨hm,c⟩,_⟩ := E.partition _ hx _ k
    have nm : m ∉ T.rows := fun t => disjoint_left.mp d b
      (mem_biUnion.mpr ⟨m,mem_inter.mpr ⟨hm,t⟩,c⟩)
    have left := E.unused_eq hx nx hu nu hl ne nl d b a
    have right := E.unused_eq hx nx hu nu (sub hm) (by rintro rfl; contradiction)
      nm (E.avoids hx hm nm) c a
    have small : E.unused (E.six x) U ⊆ E.block l ∩ E.block m :=
      subset_inter (left ▸ inter_subset_left) (right ▸ inter_subset_left)
    have eq := E.toSkeleton.unique hl (sub hm)
      (lt_of_lt_of_le (by rw [E.missing_three hx nx hu nu]; decide) (card_le_card small))
    exact eq.symm ▸ hm
  by_cases n : l ∈ T.rows
  · exact Or.inl (mem_inter.mpr ⟨hl,n⟩)
  exact Or.inr ⟨sub hl,by rintro rfl; contradiction,n,E.avoids hx hl n⟩

theorem six_injective (hx : x ∈ E.indices \ E.extra) (hy : y ∈ E.indices \ E.extra)
    (e : E.six x = E.six y) : x = y := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  obtain ⟨c,d⟩ := mem_sdiff.mp hy
  have eq : E.spread x = E.spread y := by rw [← E.determined a b,← E.determined c d,e]
  obtain ⟨l,hl,m,hm,n⟩ := one_lt_card.mp
    (show 1 < (E.spread x).card by rw [(E.size _ a).1]; decide)
  have sub := (E.size _ a).2
  exact (E.pairs l (sub hl) m (sub hm) (E.disjoint a hl hm n)).unique
    ⟨a,hl,hm⟩ ⟨c,eq ▸ hl,eq ▸ hm⟩

end Extension
end TomarPencil.TD
