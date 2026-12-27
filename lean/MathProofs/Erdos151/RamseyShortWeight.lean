import MathProofs.Erdos151.RamseyTripleDegreeSum
import MathProofs.Erdos151.RamseySideCopies
import MathProofs.Erdos151.RamseyTripleContacts

/-! At most one double supplements the six triples. Its contacts
can add at most one to the degree sum on any triple edge. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {U T : Finset Point} {x y : Point}

theorem edge_extension (tf : TriangleFreeOn A univ) (sub : T ⊆ U) (e : A.Adj x y) :
    (neighborsIn A U x).card + (neighborsIn A U y).card ≤
      (neighborsIn A T x).card + (neighborsIn A T y).card + (U \ T).card := by
  have dis : Disjoint (neighborsIn A (U \ T) x) (neighborsIn A (U \ T) y) := by
    apply disjoint_left.mpr
    intro z i j
    exact tf (mem_univ _) (mem_univ _) (mem_univ z) e
      (mem_neighbors.mp i).2 (mem_neighbors.mp j).2
  have cap := card_le_card (show neighborsIn A (U \ T) x ∪ neighborsIn A (U \ T) y ⊆ U \ T from
    union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint dis] at cap
  have split (z : Point) := links_split (G := A) (U := {z})
    (show Disjoint (U \ T) T from sdiff_disjoint)
  simp only [sdiff_union_of_subset sub,links,sum_singleton] at split
  have := split x
  have := split y
  omega

theorem silent_degree (h : Rows A L) (many : 16 ≤ (once L).card)
    (high : 26 ≤ (blank L).card + (once L).card)
    (zero : blankLoad A L = 0) (i : x ∈ triples L) :
    (neighborsIn A (triples L) x).card ≤ 1 := by
  have k := mem_triple.mp i
  have le := card_le_card (opposite_class h k (show x ∈ cls L (L x) from mem_cls.mpr rfl))
  have := triple_load A L
  by_contra! two
  have := copy_load h many (other_three k) (by omega)
  omega

theorem short_weight (h : Rows A L) (small : ∀ x, (L x).card ≤ 3)
    (size : (triples L).card = 6) (many : 16 ≤ (once L).card)
    (high : 27 ≤ (blank L).card + (once L).card)
    (room : 27 + links A (blank L) (triples L) ≤ 2*(blank L).card + (once L).card) :
    weighted A (fun x => extra (L x).card) ≤ 48 ∧
      (28 ≤ (blank L).card + (once L).card ∨ blankLoad A L = 0 →
        weighted A (fun x => extra (L x).card) ≤ 36) := by
  let U := supportOf fun x => extra (L x).card
  have sub : triples L ⊆ U := fun x i =>
    mem_filter.mpr ⟨mem_univ _,by simp [mem_triple.mp i,extra]⟩
  have shape (x) (i : x ∈ U) :
      extra (L x).card = 1 + if x ∈ triples L then 1 else 0 := by
    have low : 0 < (L x).card - 1 := (mem_filter.mp i).2
    have := small x
    simp only [extra,mem_triple]
    split <;> omega
  have rest : (U \ triples L).card + 6 + (blank L).card + (once L).card = 34 := by
    have total : U.card = 34 - ((blank L).card + (once L).card) := LowPairs.extra_support L
    have := card_sdiff_add_card_eq_card sub
    omega
  have mass0 := LowPairs.mass_bound h.thin.tf (U \ triples L)
  have single : (U \ triples L).card ≤ 1 := by omega
  have := Nat.mul_le_mul single single
  rw [sq] at mass0
  have split := TripleWalks.split_weight A sub shape
  rw [Heavy.restrict_total] at split
  have cost (a b : Point) (i : a ∈ triples L) (j : b ∈ triples L) (e : A.Adj a b) :=
    edge_degrees h many room i j e
  constructor
  · have upper := TripleWalks.degree_sum (A := A) (k := 4) sub single
      (by omega) (by omega) (fun a i b j e => by
        have := edge_extension h.thin.tf sub e
        have := cost a b i j e
        omega)
    rw [size] at upper
    omega
  intro tight
  have upper := TripleWalks.degree_sum (A := A) (k := 3) sub single
    (by omega) (by omega) (fun a i b j e => by
      have := edge_extension h.thin.tf sub e
      have := cost a b i j e
      rcases tight with big|zero
      · omega
      have := silent_degree h many (by omega) zero i
      have := silent_degree h many (by omega) zero j
      omega)
  rw [size] at upper
  omega

end Erdos151.MarkSums.TripleBlocks
