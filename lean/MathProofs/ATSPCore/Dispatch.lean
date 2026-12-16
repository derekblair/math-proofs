import MathProofs.ATSPCore.Fallback
import MathProofs.ATSPCore.Clamp
import MathProofs.ATSPCore.CallRates

/-! Optimization for every core size, with a zero-cost convention on
at most one vertex. A successful global-factor search runs this solver
once, on the original vertex set. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical

variable {V I : Type} [Fintype V]

lemma Fallback.visit_one (a b : V) (ne : b ≠ a) :
    let n := Fintype.card V
    visits (Fallback.cut a b) (Nat.clog 2 n) ≤
      4^(n-1) * (1+4*(2*n))^(Nat.clog 2 n) := by
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
  let P := Fallback.cut a b
  have q : P.letters.card = Fintype.card V - 1 := by
    simp [P,Parts.letters,Fallback.cut,card_sdiff_of_subset (subset_univ _)]
  have p : P.exits.card = 1 := by rw [Fallback.exits a b ne,card_singleton]
  apply (Word.calls_bound ..).trans
  rw [q]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply (Packing.state_bound ..).trans
  rw [length_toList,q,p,Nat.sub_add_cancel pos]

theorem Fallback.calls (a : V) :
    let n := Fintype.card V
    let k := Nat.clog 2 n
    (∑ b ∈ univ.erase a, visits (Fallback.cut a b) k) ≤
      (n-1) * (4^(n-1) * (1+4*(2*n))^k) := by
  apply sum_ceiling (by simp)
  intro b hb
  exact Fallback.visit_one a b (mem_erase.mp hb).1

variable [Fintype I] (N : Network V I) (w : V → V → ℤ)

def Answer (w : V → V → ℤ) (x : Option ℤ) :=
  if 1 < Fintype.card V then Minimum w x else x = some 0

lemma Answer.attained {x : Option ℤ} (h : Answer w x) : ∃ z, x = some z := by
  unfold Answer at h
  split at h
  · obtain ⟨z,hz,_⟩ := h
    exact ⟨z,hz⟩
  exact ⟨0,h⟩

def dispatch (S : Finset V) (L : ℕ) (E : V → V → Prop) (D : V → V → ℤ) :=
  if h : 1 < Fintype.card V then
    if (cap V L+1) * (univ \ S).card < S.card then
      Stream.optimize (N.overlay w S E D) S (cap V L)
    else Fallback.solve w (Classical.choice (Fintype.card_pos_iff.mp (by omega)))
  else some 0

theorem dispatch_correct {S : Finset V} {L : ℕ} {E : V → V → Prop} {D : V → V → ℤ}
    (hd : starts E S (L+1) = ∅) (hw : (N.overlay w S E D).represents w) :
    Answer w (dispatch N w S L E D) := by
  unfold dispatch Answer
  by_cases h : 1 < Fintype.card V
  · rw [dite_eq_left h,ite_eq_left h]
    have := Fintype.one_lt_card_iff_nontrivial.mp h
    split
    next big =>
      exact Stream.overlay_optimum ((clamp_walks E S (card_le_univ S) L).trans hd) big hw
    exact Fallback.optimum ..
  rw [dite_eq_right h,ite_eq_right h]

theorem factor_dispatch {S : Finset V} (h : Factors N S w) :
    Answer w (dispatch N w S 0 (fun _ _ => False) w) :=
  dispatch_correct N w (by simp [starts]) h.represents

def recover (L m : ℕ) :=
  (N.recognize w (cap V L) m univ).bind fun S => dispatch N w S L (N.low w) w

theorem recover_spec (L m : ℕ) :
    if ∃ S, Fits (N.Admits w L) univ m S then Answer w (recover N w L m)
    else recover N w L m = none := by
  unfold recover
  have eq := clamped_failure univ N w L m
  split
  next h =>
    cases e : N.recognize w (cap V L) m univ with
    | none => exact (eq.mp e h).elim
    | some S =>
      obtain ⟨_,_,hd,hw⟩ := N.success w e
      exact dispatch_correct N w ((clamp_walks _ S (card_le_univ S) L).symm.trans hd) hw
  next h => rw [eq.mpr h]; rfl

end ATSPCore
