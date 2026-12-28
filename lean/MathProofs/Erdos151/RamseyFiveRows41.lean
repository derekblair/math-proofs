import MathProofs.Erdos151.RamseyFiveMatch41
import MathProofs.Erdos151.RamseyFive128

/-! A mark occurs at most three times on a matching of three edges.
Every row now qualifies for the full restoration bound. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Five128
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem short41 (h : Rows A L)
    (eq : (supportOf fun z => extra (L z).card) = triples L)
    (size : (triples L).card = 6)
    (deg : ∀ x ∈ triples L, (neighborsIn A (triples L) x).card ≤ 1)
    (six : mass A (triples L) = 6) (a : Fin 6) : (row L a).card ≤ 7 := by
  let B := row L a \ group L a
  have sub : B ⊆ triples L := by
    rw [← eq]
    intro y j
    obtain ⟨m,out⟩ := mem_sdiff.mp j
    have k : a ∈ L y := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_univ _,show 0 < (L y).card - 1 from ?_⟩
    by_contra! few
    have same : {a} = L y := eq_of_subset_of_card_le (singleton_subset_iff.mpr k)
      (by rw [card_singleton]; omega)
    exact out (mem_filter.mpr ⟨mem_univ _,same.symm⟩)
  have dis : Disjoint (triples L \ B) B := sdiff_disjoint
  have pay := sum_le_sum (s := triples L \ B) fun x i => deg x (mem_sdiff.mp i).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,size,mul_one] at pay
  change links A (triples L \ B) (triples L) ≤ 6 - B.card at pay
  have total := links_join (G := A) dis
  have part := links_split (G := A) (U := triples L \ B) dis
  rw [sdiff_union_of_subset sub] at total
  rw [sdiff_union_of_subset sub,links_self] at part
  have zero : mass A B = 0 := links_independent ((h.row_ind a).subset sdiff_subset)
  have group_sub : group L a ⊆ row L a := by
    intro y i
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp i).2]; simp⟩
  have count : B.card + (group L a).card = (row L a).card := card_sdiff_add_card_eq_card group_sub
  have := h.private_cap a
  omega

set_option synthInstance.maxSize 2048 in
theorem exclude41 {X : Point → Finset Point}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 256) (t : (blank L).card = 5)
    (s : (∑ x, (L x).card) = 41) : (once L).card ≤ 22 := by
  by_contra! large
  let g := residual_of_layer ok
  have h := of_layer g ok
  have p : (once L).card = 23 := by have := five_private long ok t; omega
  have blanks := blank_four h (covers_blanks ok) t p
  have ledger := exact_ledger h
  have balance := blank_load_sum g.graph L
  have fee := gain_fee h
  have first := sum_nine_through41 ok g long s.le
  obtain ⟨eq,size,deg,six,weight,gain_bound⟩ :=
    matching41 h (g.mass_eq.trans m) t p s (by omega)
  have rows := short41 h eq size deg six
  have tight := sum_nine_with g L (fun _ => 0) (by
    intro K i
    obtain ⟨a,b,ne,lab⟩ := card_eq_two.mp (mem_powersetCard.mp i).2
    exact ordered_floor ok g ⟨a,b,ne,lab,rows b⟩)
  simp only [sum_const_zero,add_zero] at tight
  omega

end Erdos151.MarkSums.Five128
