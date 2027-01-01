import MathProofs.Erdos151.RamseyHoles109
import MathProofs.Erdos151.RamseyWindows109

/-! The five doubles left after deleting two linked sixes.  A common
mark bounds the sum of two degrees.  After excluding 84 edges this
forces all five doubles to be independent. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Pairs109

variable {V : Type*} {A : SimpleGraph V} {S C O : Finset V} {k p : ℕ}

/-- Each double shares a neighbor with at least three other doubles. -/
def Partners (A : SimpleGraph V) (S C : Finset V) : Prop :=
  ∀ x ∈ C, 3 ≤ ((C.erase x).filter fun y => (label A S x y).Nonempty).card

/-- The remaining four marks are in S, outside C and O.  The count of
ten mark incidences enters only through the degree sum on C. -/
structure Data (A : SimpleGraph V) (S C O : Finset V) (k p : ℕ) : Prop where
  thin : Thin A S 7
  size : S.card = 27
  five : C.card = 5
  rest : O.card = 18
  inside : C ∪ O ⊆ S
  disjoint : Disjoint C O
  partners : Partners A S C
  balance : links A C S = 10 + links A O C + 2*k
  empty : k = 0 → Independent A C
  budget : links A O C + 3*k + p ≤ 14
  mass_eq : mass A S = 168 + 2*p

variable [Fintype V]

/-- Two successive deletions leave at most seventeen vertices.  A
common neighbor is counted only once among the deleted vertices. -/
theorem pair (h : Thin A S 7) (n : S.card = 27) {x y : V}
    (i : x ∈ S) (j : y ∈ S) (ne : y ≠ x) (hit : (label A S x y).Nonempty) :
    9 ≤ (neighborsIn A S x).card + (neighborsIn A S y).card := by
  obtain ⟨z,m⟩ := hit
  obtain ⟨u,a,b⟩ := mem_label.mp m
  have away : y ∈ dual A S x := mem_dual.mpr ⟨j,ne,h.tf u i j a.symm b.symm⟩
  have small : (dual A (dual A S x) y).card < 18 :=
    (edge_bounds 5 (by decide) ((h.away i).away away)).1
  have pos : 0 < (label A S x y).card := card_pos.mpr ⟨z,m⟩
  have first := dual_size (G := A) i
  have second := dual_size (G := A) away
  have split := degree_split away
  omega

/-- At the minimum degree d the sum is at least both 5d and 27 − d. -/
theorem lower (h : Thin A S 7) (n : S.card = 27) (sub : C ⊆ S)
    (five : C.card = 5) (partners : Partners A S C) : 23 ≤ links A C S := by
  obtain ⟨x,i,least⟩ := exists_min_image C (fun y => (neighborsIn A S y).card)
    (card_pos.mp (by omega))
  obtain ⟨T,inc,size⟩ := exists_subset_card_eq (partners x i)
  have incl : T ⊆ C := fun _ j => (mem_erase.mp (mem_filter.mp (inc j)).1).2
  have line (y) (j : y ∈ T) :
      9 ≤ (neighborsIn A S x).card + (neighborsIn A S y).card := by
    obtain ⟨m,hit⟩ := mem_filter.mp (inc j)
    exact pair h n (sub i) (sub (incl j)) (mem_erase.mp m).1 hit
  have three := sum_le_sum line
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,size] at three
  have two := sum_le_sum (s := C \ T) fun y j => least y (mem_sdiff.mp j).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset incl,five,size] at two
  have all := sum_le_sum (s := C) fun y j => least y j
  rw [sum_const,smul_eq_mul,five] at all
  have split := sum_sdiff (f := fun y => (neighborsIn A S y).card) incl
  unfold links
  omega

open Linked109

/-- Omit one double from an independent five. The other four
must hit eleven vertices outside, since the omitted one is missed. -/
theorem omit (h : Thin A (C ∪ O) 7) (dis : Disjoint C O) (free : Independent A C)
    (five : C.card = 5) (rest : O.card = 18) : 14 ≤ links A O C := by
  have line (x) (i : x ∈ C) : 11 + (neighborsIn A O x).card ≤ links A C O := by
    let I := C.erase x
    have out := disjoint_left.mp dis i
    have sep : Disjoint I (insert x O) := by
      apply disjoint_left.mpr
      intro y j e
      rcases mem_insert.mp e with a|b
      · exact (mem_erase.mp j).1 a
      exact disjoint_left.mp dis (mem_erase.mp j).2 b
    have sub : I ∪ insert x O ⊆ C ∪ O :=
      union_subset ((erase_subset x C).trans subset_union_left)
        (insert_subset (mem_union_left _ i) subset_union_right)
    have size : I.card + 3 = 7 := by unfold I; rw [card_erase_of_mem i,five]
    have cap := cover (h.restrict sub) sep (Subset.refl I) (free.subset (erase_subset x C)) size
    have small : (insert x O \ touched A I (insert x O)).card < 9 :=
      (edge_bounds 3 (by decide) cap).1
    rw [card_sdiff_of_subset (show touched A I (insert x O) ⊆ insert x O from filter_subset _ _),
      card_insert_of_notMem out,rest] at small
    have no : ¬ (neighborsIn A I x).Nonempty := by
      rintro ⟨z,j⟩
      exact free i (mem_erase.mp (mem_neighbors.mp j).1).2 (mem_neighbors.mp j).2
    have same : touched A I (insert x O) = touched A I O := by
      ext y
      simp only [touched,mem_filter,mem_insert]
      constructor
      · rintro ⟨e|m,t⟩
        · exact (no (e ▸ t)).elim
        exact ⟨m,t⟩
      exact fun j => ⟨Or.inr j.1,j.2⟩
    rw [same] at small
    have cost := sum_le_sum (s := O) (f := fun y =>
      if (neighborsIn A I y).Nonempty then 1 else 0)
      (g := fun y => (neighborsIn A I y).card) (by
        intro y _
        split
        next pos => exact card_pos.mpr pos
        exact Nat.zero_le _)
    rw [← card_filter] at cost
    change (touched A I O).card ≤ links A O I at cost
    rw [links_flip A O I] at cost
    have total := add_sum_erase C (fun z => (neighborsIn A O z).card) i
    change (neighborsIn A O x).card + links A I O = links A C O at total
    change (19 - (touched A I O).card) < 9 at small
    omega
  have total := sum_le_sum line
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul,five] at total
  change 5*11 + links A C O ≤ 5*links A C O at total
  rw [links_flip A O C]
  omega

theorem impossible (d : Data A S C O k p)
    (inputs : mass A S = 168 → Windows109.Cuts A S S Windows109.starts ∧
      Windows109.Cuts A S S (fun a c => ¬ Windows109.seven a c)) : False := by
  have m := d.mass_eq
  have floor := Windows109.floor85 d.thin d.size (by omega) inputs
  have bound := lower d.thin d.size (subset_union_left.trans d.inside) d.five d.partners
  have cost := d.budget
  have total := d.balance
  have zero : k = 0 := by omega
  have := omit (d.thin.restrict d.inside) d.disjoint (d.empty zero) d.five d.rest
  omega

end Erdos151.Pairs109
