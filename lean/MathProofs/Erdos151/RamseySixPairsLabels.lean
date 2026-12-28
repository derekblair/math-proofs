import MathProofs.Erdos151.RamseySixDoubles
import MathProofs.Erdos151.RamseySideCopies
import MathProofs.Erdos151.RamseyMatchingCopies
import MathProofs.Erdos151.RamseyOuterGain

/-! Count doubles whose labels lie on one side of a partition.
Two distinct pairs on three marks determine the whole side. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixPairs
open Frozen TripleBlocks DoubleSides

variable {A : SimpleGraph Point} {L : Point → Label} {D B C Z : Finset Point}
  {x y z : Point} {K : Label}

def insidePairs (L : Point → Label) (D : Finset Point) (K : Label) :=
  D.filter fun z => L z ⊆ K

theorem fits (h : Rows A L) : neighborsIn A D x ⊆ insidePairs L D (other (L x)) :=
  fun _ m => mem_filter.mpr ⟨(mem_neighbors.mp m).1,near_triple h (mem_neighbors.mp m).2⟩

theorem split_pairs (h : Rows A L) (two : ∀ z ∈ D, (L z).card = 2)
    (sub : B ⊆ D) (inc : ∀ v ∈ B, L v ⊆ K) (k : K.card = 3)
    (inj : Set.InjOn L ↑B) (hit : 2 ≤ (neighborsIn A B z).card) :
    L z ⊆ other K := by
  obtain ⟨u,i,v,j,ne⟩ := one_lt_card.mp (show 1 < (neighborsIn A B z).card from hit)
  obtain ⟨a,e⟩ := mem_neighbors.mp i
  obtain ⟨b,f⟩ := mem_neighbors.mp j
  have eq : L u ∪ L v = K := by
    apply eq_of_subset_of_card_le (union_subset (inc u a) (inc v b))
    by_contra! few
    have l := two u (sub a)
    have r := two v (sub b)
    have p : L u = L u ∪ L v := eq_of_subset_of_card_le subset_union_left (by omega)
    have q : L v = L u ∪ L v := eq_of_subset_of_card_le subset_union_right (by omega)
    exact ne (inj a b (p.trans q.symm))
  intro d m
  rw [mem_other,← eq]
  exact fun u => (mem_union.mp u).elim (disjoint_left.mp (h.apart _ _ e) m)
    (disjoint_left.mp (h.apart _ _ f) m)

theorem side_slots (h : Rows A L) (two : ∀ z ∈ D, (L z).card = 2) (k : (L x).card = 3) :
    2*(insidePairs L D (L x)).card + privateSum L (L x) ≤ 15 := by
  let S := insidePairs L D (L x)
  have eq (z) (m : z ∈ S) := two z (mem_filter.mp m).1
  have out : x ∉ S := by intro i; have := eq x i; omega
  have sub (z) (m : z ∈ insert x S) : L z ⊆ L x := by
    rcases mem_insert.mp m with rfl|j
    · exact Subset.rfl
    exact (mem_filter.mp j).2
  have big (z) (m : z ∈ insert x S) : 2 ≤ (L z).card := by
    rcases mem_insert.mp m with rfl|j
    · omega
    exact (eq z j).ge
  have := inside_slots h sub big
  rw [sum_insert out,sum_congr rfl eq,sum_const,smul_eq_mul,k] at this
  change 2*S.card + _ ≤ 15
  omega

theorem side_injective (h : Rows A L) (two : ∀ z ∈ D, (L z).card = 2)
    (k : K.card = 3) (many : 11 ≤ privateSum L K) :
    Set.InjOn L ↑(insidePairs L D K) := by
  intro u i v j same
  by_contra ne
  have pair := two u (mem_filter.mp i).1
  have lab (z) (m : z ∈ ({u,v} : Finset Point)) : L z = L u := by
    rcases mem_insert.mp m with rfl|t
    · rfl
    rw [mem_singleton.mp t,same]
  have eq (z) (m : z ∈ ({u,v} : Finset Point)) : (L z).card = 2 := by rw [lab z m,pair]
  have cap := inside_slots (S := {u,v}) (K := L u) h (fun z m => (lab z m).subset)
    (fun z m => (eq z m).ge)
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,card_pair_eq_two_iff.mpr ne,pair] at cap
  have sub : L u ⊆ K := (mem_filter.mp i).2
  have rest := private_bound h (K \ L u)
  rw [card_sdiff_of_subset sub,k,pair] at rest
  have := sum_sdiff (f := fun a => (group L a).card) sub
  unfold privateSum at many rest cap
  omega

end Erdos151.MarkSums.SixPairs
