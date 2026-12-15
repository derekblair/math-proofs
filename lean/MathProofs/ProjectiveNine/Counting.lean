import Mathlib.Tactic.LinearCombination
import MathProofs.ProjectiveNine.Frame
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ProjectiveNine
open Finset

/-- Ordered pairs of distinct incidences, calculated in sorted order. -/
theorem Corner.double {q : Corner} (h : q.Legal) (i j : ℕ) :
    q.times j * (q.times i - bit i j) =
    (if i = j then 2 else 1) * q.links i j := by
  obtain ⟨a,b,_⟩ := h
  have same (x : ℕ) : bit i x * bit i x = bit i x := by unfold bit; split <;> simp
  have diff {k l x y : ℕ} (e : k < l) (t : x ≤ y) : bit l x * bit k y = 0 := by
    unfold bit
    split_ifs <;> omega
  rcases lt_trichotomy i j with d|rfl|d
  · simp only [times,links,min_eq_left d.le,max_eq_right d.le,ite_eq_right d.ne,
      show bit i j = 0 by simp [bit,d.ne'],sub_zero]
    linear_combination diff d (le_refl q.x) + diff d (le_refl q.y) + diff d (le_refl q.z) +
      diff d a + diff d b + diff d (a.trans b)
  · simp only [times,links,min_self,max_self,ite_true,show bit i i = 1 by simp [bit]]
    linear_combination same q.x + same q.y + same q.z
  · simp only [times,links,min_eq_right d.le,max_eq_left d.le,ite_eq_right d.ne',
      show bit i j = 0 by simp [bit,d.ne],sub_zero]
    linear_combination diff d (le_refl q.x) + diff d (le_refl q.y) + diff d (le_refl q.z) +
      diff d a + diff d b + diff d (a.trans b)

variable {F V : Type} [DecidableEq F] [DecidableEq V]

def Frame.special (M : Frame F V) (U : Finset V) : Finset V :=
  U.filter fun x => ∃ f ∈ M.star x, (M.rim f).card = 3

/-- The three labels assigned at each vertex retain the actual faces. -/
structure Labelled (M : Frame F V) (U : Finset V) (s : Survey F V) : Prop where
  fitsFace : ∀ f, fits (s.face f) (M.rim f).card (countU U (M.rim f))
  sorted : ∀ v, ∃ f g h, f ≠ g ∧ f ≠ h ∧ g ≠ h ∧ M.star v = {f,g,h} ∧
    s.site v = ⟨s.face f,s.face g,s.face h,shade U v⟩
  legal : ∀ v, (s.site v).Legal

namespace Labelled
variable {M : Frame F V} {U : Finset V} {s : Survey F V}

theorem time (p : Labelled M U s) (v : V) (i : ℕ) :
    (s.site v).times i = ∑ f ∈ M.star v, bit i (s.face f) := by
  obtain ⟨f,g,h,d,e,t,z,a⟩ := p.sorted v
  simp [z,a,Corner.times,d,e,t,add_assoc]

theorem color (p : Labelled M U s) (v : V) : (s.site v).c = shade U v := by
  obtain ⟨_,_,_,_,_,_,_,a⟩ := p.sorted v
  rw [a]

variable [Fintype F] [Fintype V]

theorem count (p : Labelled M U s) (i : ℕ) (g : V → ℤ) :
    ∑ v, g v * (s.site v).times i =
      ∑ f, (∑ v ∈ M.rim f, g v) * bit i (s.face f) := by
  simp_rw [p.time,Finset.mul_sum,Finset.sum_mul]
  simp_rw [show ∀ v, M.star v = univ.filter (fun f => v ∈ M.rim f) by intro v; ext; simp [M.inc],sum_filter]
  rw [sum_comm]
  simp

theorem capRow (p : Labelled M U s) (f : F) (i : ℕ) :
    ∑ v ∈ M.rim f, ((s.site v).times i - bit i (s.face f)) ≤
      2*((∑ g, bit i (s.face g)) - bit i (s.face f)) := by
  have e := p.count i (fun v => if v ∈ M.rim f then 1 else 0)
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at e
  rw [sum_sub_distrib,e,sum_const,nsmul_eq_mul,← add_sum_erase _ _ (mem_univ f),
    ← add_sum_erase _ (fun g => bit i (s.face g)) (mem_univ f),inter_self]
  simp only [add_sub_cancel_left]
  rw [mul_sum]
  apply sum_le_sum
  intro g hg
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast M.cap g f (mem_erase.mp hg).1)
    (by unfold bit; split <;> decide)

theorem pair (p : Labelled M U s) (i j k : ℕ) (hi : i < 18)
    (h : Cut.holds s (.upper i k)) : s.sum (Rule.pair i j k).row ≤ 0 := by
  have W : (∑ f, bit i (s.face f)) ≤ k := by
    simpa [Cut.holds,weight,Survey.sum,hi.ne] using h
  let a : ℤ := if i = j then 2 else 1
  let b : ℤ := if i = j then (k : ℤ)-1 else 2*k
  have E := p.count j (fun v => (s.site v).times i - bit i j)
  have E' : a * (∑ v, (s.site v).links i j) ≤ a * (b * ∑ f, bit j (s.face f)) := by
    rw [mul_sum]
    simp_rw [show ∀ v, a * (s.site v).links i j =
        ((s.site v).times i - bit i j) * (s.site v).times j by
          intro v; rw [mul_comm (_ - _), Corner.double (p.legal v)]]
    rw [E,← mul_assoc,mul_sum]
    apply sum_le_sum
    intro f _
    by_cases e : s.face f = j
    · subst j
      have t := p.capRow f i
      simp only [show bit (s.face f) (s.face f) = 1 by simp [bit],mul_one]
      unfold a b
      by_cases d : i = s.face f
      · simp only [d,bit,ite_true] at t ⊢
        simp only [d,bit] at W
        omega
      · simp only [ite_eq_right d,show bit i (s.face f) = 0 by simp [bit,Ne.symm d]] at t ⊢
        omega
    · simp [bit,e]
  have z := le_of_mul_le_mul_left E' (by unfold a; split <;> decide)
  simp only [Rule.row,Survey.sum,zero_add,← mul_sum]
  unfold b at z
  rw [neg_mul]
  omega

end Labelled
end ProjectiveNine
