import MathProofs.Erdos151.RamseySharedPair

/-! No silent double on two full groups, or on one full and
one smaller group. The second smaller row reserves five contacts. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

variable {v : Fin 6} (h : TwoSmall A L w v)
include h

theorem Frozen.TwoSmall.full_hit (i : a ∈ rest w v) (j : b ∈ rest w v)
    (d : a ≠ b) (lab : L z = {a,b}) : ¬ Silent A L z := by
  intro no
  have t := (h.silent_cost d lab no).2
  rw [h.blanks5,h.full _ i,h.full _ j] at t
  have m : b ∈ (rest w v).erase a := mem_erase.mpr ⟨d.symm,j⟩
  have l := sum_le_sum (s := ((rest w v).erase a).erase b) fun k u =>
    h.six k (mem_erase.mp (mem_erase.mp u).2).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem m,card_erase_of_mem i,h.size] at l
  have bd := h.room
  have r := h.reserve
  rw [← add_sum_erase _ _ i,← add_sum_erase _ _ m] at bd r
  have := h.three
  have := h.flip.three
  exact h.private_hit (by omega) (by omega) (by omega) h.two

theorem Frozen.TwoSmall.off_label (m : z ∈ offRow L v) (no : Silent A L z) :
    ∃ i ∈ rest w v, L z = {w,i} := by
  obtain ⟨i,j,d,iv,jv,lab⟩ := off_pair m
  by_cases iw : i = w
  · subst i
    exact ⟨j,mem_erase.mpr ⟨jv,mem_erase.mpr ⟨d.symm,mem_univ _⟩⟩,lab⟩
  have im : i ∈ rest w v := mem_erase.mpr ⟨iv,mem_erase.mpr ⟨iw,mem_univ _⟩⟩
  by_cases jw : j = w
  · subst j
    exact ⟨i,im,by rw [lab,pair_comm]⟩
  exact (h.full_hit im (mem_erase.mpr ⟨jv,mem_erase.mpr ⟨jw,mem_univ _⟩⟩) d lab no).elim

theorem Frozen.TwoSmall.through_size : (through L w).card = 3 := by
  have sub : group L w ∪ through L w = row L w := by
    ext x
    simp only [through,group,twice,row,mem_filter,mem_univ,true_and,mem_union]
    constructor
    · rintro (p|p)
      · rw [p]; simp
      exact p.2
    intro m
    by_cases b : (L x).card = 2
    · exact .inr ⟨b,m⟩
    exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by
      rw [card_singleton]; have := h.two x; omega)).symm
  have dis : Disjoint (group L w) (through L w) := by
    apply disjoint_left.mpr
    intro x p q
    have t := (mem_filter.mp (mem_filter.mp q).1).2
    rw [(mem_filter.mp p).2,card_singleton] at t
    omega
  have n := congrArg card sub
  rw [card_union_of_disjoint dis,h.first,h.lengths] at n
  omega

theorem Frozen.TwoSmall.only_shared (m : z ∈ offRow L v) : ¬ Silent A L z := by
  intro no
  obtain ⟨i,im,lab⟩ := h.off_label m no
  have t := (h.silent_cost (mem_erase.mp (mem_erase.mp im).2).1.symm lab no).2
  rw [h.blanks5,h.first,h.full _ im] at t
  have r := h.reserve
  have l := sum_le_sum (s := (rest w v).erase i) fun k u => h.six k (mem_erase.mp u).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem im,h.size] at l
  rw [← add_sum_erase _ _ im] at r
  have pos : 1 ≤ links A (offRow L v) (blank L) := by
    by_contra! none
    have sub : offRow L v ⊆ through L w := by
      intro x u
      have a := single_le_sum (f := fun y => (neighborsIn A (blank L) y).card)
        (fun _ _ => Nat.zero_le _) u
      unfold links at none
      obtain ⟨j,_,eq⟩ := h.off_label u (by unfold Silent; omega)
      exact mem_filter.mpr ⟨(mem_filter.mp u).1,by rw [eq]; simp⟩
    have := card_le_card sub
    have := h.through_size
    have := h.many
    omega
  have count := sum_le_sum (s := offRow L v) fun x _ =>
    (show 1 ≤ (if Silent A L x then 1 else 0) + (neighborsIn A (blank L) x).card by
      unfold Silent; split <;> omega)
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter] at count
  change _ ≤ ((offRow L v).filter fun x => Silent A L x).card + links A (offRow L v) (blank L) at count
  have := h.many
  obtain ⟨x,p,y,q,d⟩ := one_lt_card.mp
    (show 1 < ((offRow L v).filter fun x => Silent A L x).card by omega)
  obtain ⟨a,am,ex⟩ := h.off_label (mem_filter.mp p).1 (mem_filter.mp p).2
  obtain ⟨b,bm,ey⟩ := h.off_label (mem_filter.mp q).1 (mem_filter.mp q).2
  have ne : a ≠ b := by
    rintro rfl
    have u := h.duplicate d (ex.trans ey.symm)
      (mem_filter.mp (mem_filter.mp (mem_filter.mp p).1).1).2 (a := a) (by rw [ex]; simp)
    rw [h.full _ am] at u
    omega
  have ax := h.twelve_edges (mem_erase.mp (mem_erase.mp am).2).1.symm ex (mem_filter.mp p).2
    (by rw [h.blanks5,h.first,h.full _ am])
  have ay := h.twelve_edges (mem_erase.mp (mem_erase.mp bm).2).1.symm ey (mem_filter.mp q).2
    (by rw [h.blanks5,h.first,h.full _ bm])
  have b' : b ∈ (rest w v).erase a := mem_erase.mpr ⟨ne.symm,bm⟩
  have lc := sum_le_sum (s := ((rest w v).erase a).erase b) fun k u =>
    h.six k (mem_erase.mp (mem_erase.mp u).2).2
  have le := sum_le_sum (s := ((rest w v).erase a).erase b) fun k u =>
    h.gap k (mem_erase.mp (mem_erase.mp u).2).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem b',card_erase_of_mem am,h.size] at lc le
  have u := h.reserve
  have o := h.space
  rw [← add_sum_erase _ _ am,← add_sum_erase _ _ b'] at u o
  omega

end Erdos151
