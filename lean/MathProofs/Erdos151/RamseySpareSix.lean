import MathProofs.Erdos151.RamseyThree127

/-! On a six carrying two marks the weight and the unused loss
are both one. Shift this unit across each edge. The mixed terms
cancel, leaving just the edges between such sixes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.WalkDeficit
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem shift (q r : Point → ℕ) (lo : ∀ x, r x ≤ q x)
    (hi : ∀ x, q x + r x ≤ loss A x) :
    weighted A q ≤ weighted A r + ∑ x, (q x - r x) * ∑ y ∈ neighborsIn A univ x, loss A y := by
  have each (x) (_ : x ∈ (univ : Finset Point)) (y) (_ : y ∈ neighborsIn A univ x) :
      q x*q y + q x*r y ≤ r x*r y + r x*q y + (q x-r x)*loss A y := by
    have := Nat.mul_le_mul_left (q x-r x) (hi y)
    have eq : q x * (q y+r y) = (q x-r x) * (q y+r y) + r x * (q y+r y) := by
      rw [← add_mul,Nat.sub_add_cancel (lo x)]
    rw [mul_add (q x),mul_add (r x)] at eq
    omega
  have flip : (∑ x, ∑ y ∈ neighborsIn A univ x, q x*r y) =
      ∑ x, ∑ y ∈ neighborsIn A univ x, r x*q y := by
    simp only [neighborsIn,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [A.adj_comm,mul_comm]
  have total := sum_le_sum fun x i => sum_le_sum (each x i)
  simp only [sum_add_distrib,← mul_sum] at total flip
  simp only [weighted,← mul_sum]
  omega

private def spareSix (i d : ℕ) := if i = 2 ∧ d = 6 then 1 else 0

private theorem prices : ∀ i ≤ 3, ∀ d ≤ 8, 6 ≤ d → d+i ≤ 9 →
    let r := spareSix i d
    r ≤ extra i ∧ extra i + r ≤ 8-d ∧
    r + (if i = 3 then 1 else 0) ≤ (if d = 6 then 1 else 0) ∧
    (extra i-r)*(11-d) + 48 + 2*(if i = 3 then 1 else 0) ≤
      10*extra i + 6*d + 2*gain i d + 2*r := by decide +kernel

private theorem demand (h : Thin A univ 8) (m : mass A univ = 254) (x : Point) :
    11 - (neighborsIn A univ x).card ≤ ∑ y ∈ neighborsIn A univ x, loss A y := by
  have need := demand127 h m (no_refund h) x
  have := no_fives127 h m (no_refund h) x
  simp only [mem_sevens,mem_sixes] at need
  by_cases six : (neighborsIn A univ x).card = 6
  · have := around h x
    have line := stronger_line h x
    rw [show bonus A x = 1 by simp [bonus,six,no_tight_cut h]] at line
    omega
  split_ifs at need <;> omega

private theorem price {i d u k : ℕ} (lo : 6 ≤ d) (hi : d ≤ 8) (ok : d+i ≤ 9)
    (need : 11-d ≤ u) (cap : extra i ≤ k) :
    (extra i-spareSix i d)*u + 48 + 2*(if i = 3 then 1 else 0) + 11*k ≤
      10*extra i + 6*d + 2*gain i d + 2*spareSix i d + k*u + k*d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le need
  have base := (prices i (by omega) d hi lo ok).2.2.2
  have := Nat.mul_le_mul_right n (show extra i-spareSix i d ≤ k by omega)
  have split : k*(11-d) + k*d = k*11 := by
    rw [← mul_add,Nat.sub_add_cancel (by omega : d ≤ 11)]
  rw [mul_add _ (11-d) n,mul_add k (11-d) n]
  omega

private theorem four_cap (h : Rows A L) (t : (blank L).card = 4)
    (full : mass A (blank L) = 8) (y : Point) : (neighborsIn A (blank L) y).card ≤ 2 := by
  let B := neighborsIn A (blank L) y
  have sub : B ⊆ blank L := filter_subset _ _
  have ind : Independent A B := DoubleSides.side_ind h.thin.tf (blank L) y
  have lim := h.blanks.cap _ sub ind
  change B.card ≤ 2
  by_contra! many
  have size : (blank L \ B).card = 1 := by rw [card_sdiff_of_subset sub,t]; omega
  obtain ⟨x,eq⟩ := card_eq_one.mp size
  have small := LowPairs.mass_bound h.thin.tf (blank L \ B)
  rw [size] at small
  have split := links_join (G := A) (show Disjoint (blank L \ B) B from sdiff_disjoint)
  have zero : mass A B = 0 := links_independent ind
  rw [sdiff_union_of_subset sub,zero,eq,links,sum_singleton] at split
  rw [eq] at small
  have := card_le_card (show neighborsIn A B x ⊆ B from filter_subset _ _)
  omega

private theorem four_spare (h : Rows A L) (m : mass A univ = 254) (r : Point → ℕ)
    (lo : ∀ x, r x ≤ extra (L x).card) (hi : ∀ x, extra (L x).card + r x ≤ loss A x)
    (t : (blank L).card = 4) (full : mass A (blank L) = 8) :
    12 + 2*(∑ x, extra (L x).card) + 2*(∑ x, r x) ≤ 36 + 2*blankLoad A L := by
  have low := sum_le_sum (s := blank L) fun x _ =>
    (show 3 ≤ ∑ y ∈ neighborsIn A univ x, loss A y by
      have := demand127 h.thin m (no_refund h.thin) x
      omega)
  rw [sum_const,smul_eq_mul,t,TripleWalks.by_middle] at low
  have each (x) (_ : x ∈ (univ : Finset Point)) :
      (neighborsIn A (blank L) x).card * loss A x + 2*extra (L x).card + 2*r x +
        2*(neighborsIn A univ x).card ≤
        16 + 2*((neighborsIn A (blank L) x).card * extra (L x).card) := by
    have := lo x
    have pay := hi x
    have := h.thin.deg (mem_univ x)
    have := four_cap h t full x
    unfold loss at pay ⊢
    rcases (show (neighborsIn A (blank L) x).card = 0 ∨
      (neighborsIn A (blank L) x).card = 1 ∨ (neighborsIn A (blank L) x).card = 2
      by omega) with a|a|a <;> rw [a] <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at total
  unfold mass at m
  unfold blankLoad
  omega

set_option maxHeartbeats 800000 in
private theorem shifted (h : Rows A L) (m : mass A univ = 254)
    {k : ℕ} (cap : ∀ x, extra (L x).card ≤ k) :
    ∃ D v : ℕ, D + (triples L).card ≤ (sixes A).card ∧ 2*v ≤ D^2 ∧
      weighted A (fun x => extra (L x).card) + 108 + 2*(triples L).card +
          k*(2*(sixes A).card) ≤ 10*(∑ x, extra (L x).card) + 2*gains A L + 2*D + v + 6*k ∧
      ((blank L).card = 4 → mass A (blank L) = 8 →
        12 + 2*(∑ x, extra (L x).card) + 2*D ≤ 36 + 2*blankLoad A L) := by
  let r := fun x => spareSix (L x).card (neighborsIn A univ x).card
  have floor := no_fives127 h.thin m (no_refund h.thin)
  have small (x) : (L x).card ≤ 3 := by have := floor x; have := h.degree x; omega
  have per (x) := prices _ (small x) _ (h.thin.deg (mem_univ x)) (floor x) (h.degree x)
  have lo (x) : r x ≤ extra (L x).card := (per x).1
  have hi (x) : extra (L x).card + r x ≤ loss A x := (per x).2.1
  refine ⟨∑ x, r x,weighted A r,?_,weighted_bound h.thin.tf r,?_,four_spare h m r lo hi⟩
  · have sub := sum_le_sum (s := univ) fun x _ => (per x).2.2.1
    simp only [sum_add_distrib,← card_filter] at sub
    exact sub
  have total := sum_le_sum (s := univ) fun x j =>
    price (floor x) (h.thin.deg j) (h.degree x) (demand h.thin m x) (cap x)
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at total
  have moved := shift (fun x => extra (L x).card) r lo hi
  have scale : k*(∑ x, ∑ y ∈ neighborsIn A univ x, loss A y) + k*(2*(sixes A).card) =
      k*126 := by rw [← mul_add,supply127 h.thin m (no_refund h.thin)]
  have edges : k*mass A univ = k*254 := by rw [m]
  unfold mass at m edges
  unfold gains triples
  dsimp only [r] at moved ⊢
  omega

set_option maxHeartbeats 800000 in
theorem three_spare127 (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 254)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 3) : (triples L).card ≠ 1 := by
  intro e
  have floor := no_fives127 h.thin m (no_refund h.thin)
  obtain ⟨D,v,sub,square,pay,_⟩ := shifted h m (k := 2) (by
    intro x
    have := floor x
    have := h.degree x
    unfold extra
    omega)
  have few := three_sixes127 h.thin m
  have wt : (∑ x, extra (L x).card) = 9 := by rw [extra_weight,s,t]
  have both := weighted_bound h.thin.tf (fun x => extra (L x).card)
  have gain := gain127 h m (no_refund h.thin)
  rw [wt] at pay both gain
  have blankCap := LowPairs.mass_bound h.thin.tf (blank L)
  rw [t] at blankCap
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at bonus
  have : D ≤ 2 := by omega
  interval_cases D <;> omega

set_option maxHeartbeats 800000 in
theorem four_spare127 (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 254)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 4) : (triples L).card ≠ 0 := by
  intro e
  have floor := no_fives127 h.thin m (no_refund h.thin)
  obtain ⟨D,v,sub,square,pay,spareBound⟩ := shifted h m (k := 1) (by
    intro x
    have := floor x
    have := h.degree x
    have ne : (L x).card ≠ 3 := by
      intro i
      have := card_pos.mpr (show (triples L).Nonempty from ⟨x,mem_triple.mpr i⟩)
      omega
    unfold extra
    omega)
  have few := three_sixes127 h.thin m
  have wt : (∑ x, extra (L x).card) = 10 := by rw [extra_weight,s,t]
  rw [wt] at pay spareBound
  have blankCap := LowPairs.mass_bound h.thin.tf (blank L)
  rw [t] at blankCap
  have budget := p.budget h
  unfold RestorationBudget at budget
  have bonus := net_bonus h p long (n := 4) s (by decide)
  rw [show Nat.choose 4 2 = 6 by decide] at bonus
  have : D ≤ 3 := by omega
  have full : mass A (blank L) = 8 := by interval_cases D <;> omega
  have := spareBound t full
  interval_cases D <;> omega

end Erdos151.MarkSums.WalkDeficit
