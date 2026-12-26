import MathProofs.ATSPCore.Combine

/-! Join two differently sized tagged results with explicit sign
extension. One extra payload bit prevents overflow on finite sums. -/
namespace ATSPCore.Circuit

variable {b B w t p u q : ℕ} {r : Run (Scalar b)} {s : Run (Scalar B)}
  {x y : Option ℤ}

def extend (w : ℕ) (a : Scalar b) : Scalar w
  | none => a none
  | some i => a (some ⟨min i.val b,Nat.lt_succ_of_le (min_le_right ..)⟩)

lemma extended (h : Safe b x) (w : ℕ) :
    extend w (packed b x) = packed w x := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    apply Bool.eq_iff_iff.mpr
    simp only [extend,packed,decide_eq_true_eq]
    rcases le_total i.val b with lo|hi
    · rw [min_eq_left lo]
    rw [min_eq_right hi]
    exact (sign h le_rfl).trans (sign h hi).symm

lemma safe_larger (h : Safe b x) (l : b ≤ w) : Safe w x := by
  have := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) l
  unfold Safe fits at *
  omega

def widen (w : ℕ) (r : Run (Scalar b)) :=
  r.seq (b+2) fun a => (⟨extend w a,w+2,w+2⟩ : Run (Scalar w))

lemma Models.widened (h : Models r x t p) (l : b ≤ w) :
    Models (widen w r) x (t+(w+2)) (p+2*(w+2)) := by
  refine ⟨?_,safe_larger h.safe l,Nat.add_le_add_right h.work _,?_⟩
  · change extend w r.value = _
    rw [h.value,extended h.safe]
  change max r.peak (b+2+(w+2)) ≤ _
  have := h.liveBits
  omega

def joinedWidth (b B : ℕ) := max b B+1

lemma total_safe (a : Safe b x) (d : Safe B y) :
    Safe (joinedWidth b B) (Word.combine x y) := by
  have h := safe_larger a (le_max_left b B)
  have g := safe_larger d (le_max_right b B)
  cases x with
  | none => exact safe_zero _
  | some i =>
    cases y with
    | none => exact safe_zero _
    | some j =>
      change fits i (max b B) at h
      change fits j (max b B) at g
      change fits (i+j) (max b B+1)
      unfold fits at *
      rw [pow_succ]
      omega

def together (c : Arithmetic (joinedWidth b B)) (r : Run (Scalar b)) (s : Run (Scalar B)) :=
  joinNet c.plus (widen _ r) (widen _ s)

theorem combined (c : Arithmetic (joinedWidth b B)) (a : Models r x t p) (d : Models s y u q) :
    let w := joinedWidth b B
    Models (together c r s) (Word.combine x y)
      (t+u+unitCost w) (max p q+2*(w+2)+unitCost w) := by
  have h := a.widened ((le_max_left b B).trans (Nat.le_succ _))
  have g := d.widened ((le_max_right b B).trans (Nat.le_succ _))
  apply (h.join g c.addSize c.sums (total_safe a.safe d.safe)).mono <;>
    simp only [unitCost,joinedWidth,Nat.succ_eq_add_one] <;> omega

end ATSPCore.Circuit
