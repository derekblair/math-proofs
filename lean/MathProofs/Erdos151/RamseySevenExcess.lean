import MathProofs.Erdos151.RamseyEightSixes

/-! With seven sixes, sum the neighbor deficits on the sixes and
separately on the eights. Each edge among the sevens raises the
lower bound for the internal degree sum on the sixes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem outside_low (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card)
    (b : (sixes A).card = 7) (c : (sevens A).card = 6) :
    2 * mass A (sixes A) + 3 * links A (sixes A) (sevens A) + mass A (sevens A) ≤ 63 := by
  let D := univ \ (sixes A ∪ sevens A)
  have dis : Disjoint (sixes A) (sevens A) := by
    apply disjoint_left.mpr
    intro x i j
    have := mem_sixes.mp i
    have := mem_sevens.mp j
    omega
  have sep : Disjoint D (sixes A ∪ sevens A) := sdiff_disjoint
  have whole : D ∪ (sixes A ∪ sevens A) = univ := sdiff_union_of_subset (subset_univ _)
  have size : D.card = 21 := by
    unfold D
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_union_of_disjoint dis,b,c]
  have row (x : Point) (_ : x ∈ D) :
      3 ≤ 2*(neighborsIn A (sixes A) x).card + (neighborsIn A (sevens A) x).card := by
    have := h.deg (mem_univ x)
    have := six_seven_row h m lo x
    omega
  have need := sum_le_sum row
  rw [sum_const,smul_eq_mul,size,sum_add_distrib,← mul_sum] at need
  change 21*3 ≤ 2 * links A D (sixes A) + links A D (sevens A) at need
  have left : links A (sixes A) univ = 42 := by
    rw [links,sum_congr (s₁ := sixes A) rfl (fun _ i => mem_sixes.mp i),sum_const,smul_eq_mul,b]
  have right : links A (sevens A) univ = 42 := by
    rw [links,sum_congr (s₁ := sevens A) rfl (fun _ i => mem_sevens.mp i),sum_const,smul_eq_mul,c]
  have u := links_add (G := A) (U := sixes A) sep
  have v := links_add (G := A) (U := sevens A) sep
  rw [whole,links_add dis,links_self,links_flip A (sevens A),links_flip A univ,left] at u
  rw [whole,links_add dis,links_self,links_flip A univ,right] at v
  omega

private theorem seven_sixes (h : Thin A univ 8) (m : mass A univ = 252)
    (lo : ∀ x, 6 ≤ (neighborsIn A univ x).card)
    (b : (sixes A).card = 7) (c : (sevens A).card = 6) :
    42 + mass A (sevens A) ≤ 4 * mass A (sixes A) := by
  have row (x) (i : x ∈ sixes A) :
      5 ≤ 2*(neighborsIn A (sixes A) x).card + (neighborsIn A (sevens A) x).card := by
    have := mem_sixes.mp i
    have := six_seven_row h m lo x
    omega
  have total := sum_le_sum row
  rw [sum_const,smul_eq_mul,b,sum_add_distrib,← mul_sum] at total
  change 7*5 ≤ 2 * mass A (sixes A) + links A (sixes A) (sevens A) at total
  have := outside_low h m lo b c
  omega

structure MissedSeven (A : SimpleGraph Point) (L : Point → Label) : Prop where
  six : ∀ x, x ∈ triples L ↔ (neighborsIn A univ x).card = 6
  count : (sevens A).card = 6
  eighteen : mass A (sevens A) ≤ 18
  fourteen : 14 ≤ mass A (triples L)
  double : ∀ {x}, (L x).card = 2 → (neighborsIn A (triples L) x).card = 0 →
    x ∈ sevens A ∧ 4 ≤ (neighborsIn A (sevens A) x).card
  isolated : ∀ {x}, x ∈ triples L → (neighborsIn A (triples L) x).card = 0 →
    5 ≤ (neighborsIn A (sevens A) x).card

structure SevenExcess (A : SimpleGraph Point) (L : Point → Label) : Prop where
  small : ∀ x, (L x).card ≤ 3
  size : (triples L).card = 7
  twelve : 12 ≤ mass A (triples L)
  miss : ∀ {x}, (L x).card = 2 → (neighborsIn A (triples L) x).card = 0 → MissedSeven A L

theorem seven_excess (h : Rows A L) (m : mass A univ = 252)
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 75) :
    SevenExcess A L := by
  have lo := six_lower h m excess
  have small (x) : (L x).card ≤ 3 := by have := h.degree x; have := lo x; omega
  have size : (triples L).card = 7 := by have := count_triples small; omega
  have sub : triples L ⊆ sixes A := by
    intro x i
    have := mem_triple.mp i
    have := lo x
    have := h.degree x
    exact mem_sixes.mpr (by omega)
  obtain ⟨upper,count⟩ := degree_counts h.thin m lo
  by_cases eight : (sixes A).card = 8
  · obtain ⟨total,hit⟩ := eight_sixes h m lo eight sub size
    refine ⟨small,size,total.ge,?_⟩
    intro x d zero
    have := hit x d
    omega
  have := card_le_card sub
  have b : (sixes A).card = 7 := by omega
  have c : (sevens A).card = 6 := by omega
  have eq := eq_of_subset_of_card_le sub (by omega)
  have line := seven_sixes h.thin m lo b c
  rw [← eq] at line
  obtain ⟨_,even⟩ := mass_even A (triples L)
  have six (x) : x ∈ triples L ↔ (neighborsIn A univ x).card = 6 := by
    rw [eq,mem_sixes]
  have missed (x) (zero : (neighborsIn A (triples L) x).card = 0) :
      11 ≤ (neighborsIn A univ x).card + (neighborsIn A (sevens A) x).card := by
    have t := six_seven_row h.thin m lo x
    rw [← eq,zero] at t
    omega
  have dbl {x : Point} (d : (L x).card = 2) (zero : (neighborsIn A (triples L) x).card = 0) :
      x ∈ sevens A ∧ 4 ≤ (neighborsIn A (sevens A) x).card := by
    have ne : (neighborsIn A univ x).card ≠ 6 :=
      fun e => by have := mem_triple.mp ((six x).mpr e); omega
    have := h.degree x
    have := lo x
    have := missed x zero
    exact ⟨mem_sevens.mpr (by omega),by omega⟩
  refine ⟨small,size,by omega,?_⟩
  intro x d zero
  obtain ⟨i,n⟩ := dbl d zero
  have := mass_erase A i
  have cap := Thin.six_mass (h.thin.restrict (subset_univ (sevens A))).tf c
  refine ⟨six,c,cap,by omega,dbl,?_⟩
  intro y j no
  have := (six y).mp j
  have := missed y no
  omega

end Erdos151.MarkSums.TripleBlocks
