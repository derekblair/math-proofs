import MathProofs.Erdos151.RamseyLoss129Rows

/-! Weight the sixteen units once when all labels have size
at most two. Otherwise weight them twice, retaining a saving
of six from each larger label. Both estimates exclude seven
or more blanks at forty incidences and 129 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit

variable {A : SimpleGraph Point} {L : Point → Label}

namespace Loss129

private def saving (i : ℕ) := if 3 ≤ i then 6 else 0

set_option maxHeartbeats 800000 in
private theorem price {d i u z r k : ℕ} (lo : 5 ≤ d) (hi : d ≤ 8)
    (cap : d+i ≤ 9) (below : z ≤ u) (lim : u ≤ d*3)
    (budget : u + 46 = r + d*(8-d) + 6*d)
    (factor : k = 2 ∨ (k = 1 ∧ i ≤ 2)) :
    extra i * z + saving i ≤ 3*extra i + k*r + 2*gain i d := by
  have spare : u ≤ r+3 := by interval_cases d <;> omega
  by_cases small : i ≤ 2
  · have le : extra i ≤ 1 := by unfold extra; omega
    rw [saving,if_neg (by omega : ¬ 3 ≤ i)]
    rcases (show extra i = 0 ∨ extra i = 1 by omega) with q|q
    · rw [q]
      omega
    rw [q]
    rcases factor with rfl|⟨rfl,_⟩ <;> omega
  have large : k = 2 := by omega
  rw [large,saving,if_pos (by omega : 3 ≤ i)]
  rcases (show (i = 3 ∧ d = 5) ∨ (i = 3 ∧ d = 6) ∨ (i = 4 ∧ d = 5) by omega)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show extra 3 = 2 by decide]
    omega
  · rw [show extra 3 = 2 by decide,show gain 3 6 = 2 by decide]
    omega
  rw [show extra 4 = 3 by decide,show gain 4 5 = 6 by decide]
  omega

theorem weight (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x)) :
    weighted A (fun x => extra (L x).card) ≤
      3*(∑ x, extra (L x).card) + 26 + 2*gains A L := by
  have bound (k : ℕ) (factor : k = 2 ∨ (k = 1 ∧ ∀ x, (L x).card ≤ 2)) :
      weighted A (fun x => extra (L x).card) + (∑ x, saving (L x).card) ≤
        3*(∑ x, extra (L x).card) + k*16 + 2*gains A L := by
    have each (x) (i : x ∈ (univ : Finset Point)) :
        extra (L x).card * (∑ y ∈ neighborsIn A univ x, extra (L y).card) +
          saving (L x).card ≤
        3*extra (L x).card + k*available A x + 2*gain (L x).card (neighborsIn A univ x).card := by
      have upper := sum_le_sum (s := neighborsIn A univ x) fun y _ =>
        (show loss A y ≤ 3 by have := min_five h.thin y; unfold loss; omega)
      rw [sum_const,smul_eq_mul] at upper
      refine price (min_five h.thin x) (h.thin.deg i) (h.degree x) ?_ upper
        (need h.thin m cuts x).2 (factor.imp_right fun e => ⟨e.1,e.2 x⟩)
      refine sum_le_sum fun y _ => ?_
      have := h.degree y
      unfold extra loss
      omega
    have all := sum_le_sum each
    simp only [sum_add_distrib,← mul_sum,total h.thin m cuts] at all
    simpa only [weighted,← mul_sum,gains] using all
  by_cases small : ∀ x, (L x).card ≤ 2
  · have := bound 1 (.inr ⟨rfl,small⟩)
    omega
  obtain ⟨x,i⟩ := not_forall.mp small
  have paid := single_le_sum (s := univ) (f := fun y => saving (L y).card)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [saving,if_pos (by omega : 3 ≤ (L x).card)] at paid
  have := bound 2 (.inl rfl)
  omega

end Loss129

theorem six_blanks129 (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 258)
    (cuts : ∀ x, (neighborsIn A univ x).card = 8 → 134 ≤ mass A (dual A univ x))
    (s : (∑ x, (L x).card) = 40) : (blank L).card ≤ 6 := by
  have low := Loss129.blanks h m cuts
  have high := Loss129.weight h m cuts
  rw [extra_weight,s] at low high
  have cap := sum_le_sum fun x i => h.blanks.deg (v := x) i
  rw [sum_const,smul_eq_mul] at cap
  change mass A (blank L) ≤ (blank L).card * 3 at cap
  obtain ⟨_,even⟩ := mass_even A (blank L)
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at bonus
  omega

end Erdos151.MarkSums
