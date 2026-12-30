import MathProofs.Erdos151.RamseyPrivate
import MathProofs.Erdos151.RamseyLinks

/-! The seventh vertex of an independent seven leaves the other six
as a maximum independent set among its nonneighbors. Count the excess
over one contact separately on its neighborhood. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Contact97

variable {V : Type*} {G : SimpleGraph V} {S I D P : Finset V} {x : V}

def missed (G : SimpleGraph V) (D P : Finset V) (x : V) :=
  (neighborsIn G D x).filter fun y => (neighborsIn G P y).card = 0

def extra (G : SimpleGraph V) (D P : Finset V) (x : V) :=
  ∑ y ∈ neighborsIn G D x, ((neighborsIn G P y).card - 1)

theorem at_most_one (h : Thin G S 7) (sub : D ⊆ S) (inside : P ⊆ S)
    (sep : Disjoint D P) (i : x ∈ S) (free : Independent G P) (six : P.card = 6) :
    (missed G D P x).card ≤ 1 := by
  let M := missed G D P x
  have incl : M ⊆ D := (filter_subset _ _).trans (filter_subset _ _)
  have ind : Independent G M := (neighbors_independent h.tf i).subset
    ((filter_subset _ _).trans (filter_subset_filter _ sub))
  have avoid {y z} (a : y ∈ M) (b : z ∈ P) (e : G.Adj y z) : False :=
    (not_nonempty_iff_eq_empty.mpr (card_eq_zero.mp (mem_filter.mp a).2))
      ⟨z,mem_neighbors.mpr ⟨b,e⟩⟩
  have cap := h.cap (M ∪ P) (union_subset (incl.trans sub) inside) (by
    intro u v a b e
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
    · exact ind a b e
    · exact avoid a b e
    · exact avoid b a e.symm
    exact free a b e)
  rw [card_union_of_disjoint (sep.mono_left incl),six] at cap
  change M.card ≤ 1
  omega

theorem count (h : Thin G S 7) (sub : D ⊆ S) (inside : I ⊆ S)
    (sep : Disjoint D I) (i : x ∈ I) (free : Independent G I) (small : P ⊆ I)
    (out : x ∉ P) (six : P.card = 6) (size : D.card = 15) :
    24 + extra G D P x ≤
      links G P D + (neighborsIn G D x).card + (missed G D P x).card := by
  let N := neighborsIn G D x
  let W := D \ N
  have ns : N ⊆ D := filter_subset _ _
  have rem : W ∪ P ⊆ dual G S x := by
    intro y j
    rcases mem_union.mp j with j|j
    · obtain ⟨k,l⟩ := mem_sdiff.mp j
      exact mem_dual.mpr ⟨sub k,fun e => disjoint_left.mp sep k (e.symm ▸ i),
        fun e => l (mem_neighbors.mpr ⟨k,e⟩)⟩
    exact mem_dual.mpr ⟨inside (small j),fun e => out (e ▸ j),free i (small j)⟩
  have lower := ((h.away (inside i)).restrict rem).into_maximum six (free.subset small)
    ((sep.mono_left sdiff_subset).mono_right small)
  change 2 * W.card ≤ links G W P + 6 at lower
  have eql : W.card = 15 - N.card := by rw [show W = D \ N from rfl,card_sdiff_of_subset ns,size]
  have all : links G P D = links G W P + links G N P := by
    rw [links_flip,← links_add (show Disjoint W N from sdiff_disjoint),
      show W ∪ N = D from sdiff_union_of_subset ns]
  have each (y) (_ : y ∈ N) :
      1 + ((neighborsIn G P y).card - 1) =
        (neighborsIn G P y).card + (if (neighborsIn G P y).card = 0 then 1 else 0) := by
    split <;> omega
  have part := sum_congr rfl each
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at part
  change N.card + extra G D P x = links G N P + (missed G D P x).card at part
  change 24 + extra G D P x ≤ links G P D + N.card + (missed G D P x).card
  omega

def Pattern (G : SimpleGraph V) (D P : Finset V) (x : V) : Prop :=
  let d := (neighborsIn G D x).card
  let z := (missed G D P x).card
  let e := extra G D P x
  (d = 5 ∧ z = 1 ∧ e = 0) ∨ (d = 6 ∧ z = 0 ∧ e = 0) ∨ (d = 6 ∧ z = 1 ∧ e ≤ 1)

theorem pattern (h : Thin G S 7) (sub : D ⊆ S) (inside : I ⊆ S)
    (sep : Disjoint D I) (i : x ∈ I) (free : Independent G I) (small : P ⊆ I)
    (out : x ∉ P) (six : P.card = 6) (size : D.card = 15)
    (room : (neighborsIn G D x).card ≤ 6) (cost : links G P D = 18) :
    Pattern G D P x := by
  have := at_most_one h sub (small.trans inside) (sep.mono_right small) (inside i)
    (free.subset small) six
  have := count h sub inside sep i free small out six size
  unfold Pattern
  dsimp only
  omega

theorem sharpen (h : Thin G S 7) (room : ∀ x ∈ S, (neighborsIn G S x).card ≤ 6)
    (six : P.card = 6) (s : I ⊆ S) (free : Independent G I) (n : I.card = 7) (pairs : P ⊆ I)
    (size : (S \ I).card = 15) (cost : 18 ≤ links G P (S \ I)) :
    19 ≤ links G P (S \ I) ∨ (links G P (S \ I) = 18 ∧ ∃ x ∈ I \ P, Pattern G (S \ I) P x) := by
  by_cases high : 19 ≤ links G P (S \ I)
  · exact .inl high
  have eq : links G P (S \ I) = 18 := by omega
  obtain ⟨x,j⟩ := card_pos.mp (show 0 < (I \ P).card by
    rw [card_sdiff_of_subset pairs,n,six]; decide)
  obtain ⟨i,out⟩ := mem_sdiff.mp j
  have bound : (neighborsIn G (S \ I) x).card ≤ 6 :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (room x (s i))
  exact .inr ⟨eq,x,j,pattern h sdiff_subset s sdiff_disjoint i free pairs out six size bound eq⟩

end Erdos151.Contact97
