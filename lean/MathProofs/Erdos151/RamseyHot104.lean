import MathProofs.Erdos151.RamseyParity104

/-! A split of the last 132-edge profile. Unless some eight leaves 68
or 69 edges, the sum over ordered double contacts is forced to four
and every eight sees exactly two sevens. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Hot104
open Parity103 Parity104
open Frozen (blank once mem_once)

abbrev Label := Finset (Fin 6)
variable {A : SimpleGraph V} {L : V → Label}

def weight (L : V → Label) (x : V) := (L x).card - 1

def total (A : SimpleGraph V) (L : V → Label) :=
  ∑ x, ∑ y ∈ neighborsIn A univ x, weight L x * weight L y

theorem small (t : (blank L).card = 2) (p : (once L).card = 24)
    (s : (∑ x, (L x).card) = 40) (z : V) : (L z).card ≤ 2 := by
  have one : once L = univ.filter fun x => (L x).card = 1 := by
    ext x
    simp [mem_once]
  have zero : blank L = univ.filter fun x => (L x).card = 0 := by
    ext x
    simp [blank]
  rw [one] at p
  rw [zero] at t
  have line (x : V) (_ : x ∈ univ) :
      2 ≤ (L x).card + 2*(if (L x).card = 0 then 1 else 0) +
        (if (L x).card = 1 then 1 else 0) := by split_ifs <;> omega
  by_contra! big
  have strict := sum_lt_sum line ⟨z,mem_univ _,by omega⟩
  simp only [sum_add_distrib,← mul_sum,← card_filter,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,s,t,p] at strict
  omega

/-- The second alternative records both the contact sum and all 26 deletions. -/
def Rigid (A : SimpleGraph V) (L : V → Label) : Prop :=
  total A L = 4 ∧ (univ.filter fun x => deg A x = 8).card = 26 ∧
    ∀ x, deg A x = 8 → mass A (dual A univ x) = 140 ∧ load A x = 2

theorem cases132 (h : Thin A univ 8) (m : mass A univ = 264)
    (t : (blank L).card = 2) (p : (once L).card = 24) (s : (∑ x, (L x).card) = 40)
    (full : ∀ x, deg A x + max 1 (L x).card = 9)
    (four : 4 ≤ total A L) :
    (∃ x, deg A x = 8 ∧ (mass A (dual A univ x) = 136 ∨ mass A (dual A univ x) = 138)) ∨
      Rigid A L := by
  have degree (x : V) : deg A x = 7 ∨ deg A x = 8 := by
    have := small t p s x
    have := full x
    omega
  have w : weight L = loss A := by
    funext x
    have := full x
    change (L x).card - 1 = 8 - deg A x
    omega
  have sumD : ∑ x, deg A x = 264 := m
  have eight : (univ.filter fun x => deg A x = 8).card = 26 := by
    have line (x : V) (_ : x ∈ univ) : deg A x = 7 + (if deg A x = 8 then 1 else 0) := by
      rcases degree x with d|d <;> rw [d] <;> decide
    have all := sum_congr (s₁ := univ) rfl line
    rw [sumD,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← card_filter] at all
    omega
  have bank : ∑ x, load A x = 56 := by
    have line (x : V) (_ : x ∈ univ) : deg A x * loss A x + 7*deg A x = 56 := by
      change deg A x * (8-deg A x) + 7*deg A x = 56
      rcases degree x with d|d <;> rw [d]
    have all := sum_congr (s₁ := univ) rfl line
    rw [sum_add_distrib,← mul_sum,sumD,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at all
    unfold load
    rw [count]
    omega
  have inside : total A L = ∑ x, loss A x * load A x := by
    unfold total load
    simp only [w,mul_sum]
  apply or_iff_not_imp_left.mpr
  intro no
  have need (x : V) (d : deg A x = 8) : 2 ≤ load A x := by
    have := Parity104.split h x
    by_contra! few
    exact no ⟨x,d,by omega⟩
  have line (x : V) (_ : x ∈ univ) :
      loss A x * load A x + 2*(if deg A x = 8 then 1 else 0) ≤ load A x := by
    change (8-deg A x) * load A x + _ ≤ _
    rcases degree x with d|d
    · simp [d]
    simpa [d] using need x d
  have all := sum_le_sum line
  rw [sum_add_distrib,← inside,← mul_sum,← card_filter,eight,bank] at all
  refine ⟨by omega,eight,?_⟩
  intro x d
  have exactLoad : load A x = 2 := by
    by_contra diff
    have strict := sum_lt_sum line ⟨x,mem_univ _,by
      change (8-deg A x) * load A x + _ < _
      have := need x d
      simp [d]
      omega⟩
    rw [sum_add_distrib,← inside,← mul_sum,← card_filter,eight,bank] at strict
    omega
  have := Parity104.split h x
  exact ⟨by omega,exactLoad⟩

end Erdos151.Hot104
