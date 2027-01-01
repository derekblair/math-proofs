import MathProofs.DyadicRank.CachedPanel
import MathProofs.DyadicRank.SignedArray

/-! The integer projection is built once. The determinant and the
numerator of each entry use a common panel width. The right factor
is a vector of original row identifiers into the shared host. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Sparse Finset
variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}

def spanBits (n d : ℕ) :=
  (Nat.clog 2 (d+1) + Nat.clog 2 (limit (Fin n)))*(d+1)+1

theorem span_mono (n : ℕ) : Monotone (spanBits n) := by
  intro i j h
  exact Nat.succ_le_succ (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.succ_le_succ h)) _) (Nat.succ_le_succ h))

theorem cap_lt (n d : ℕ) : Gram.cap (d+1) (limit (Fin n)) < 2^spanBits n d := by
  have he := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Gram.cap_bits (d+1) (limit (Fin n))))
  rw [spanBits,pow_succ]
  have hh : 0 < 2^((Nat.clog 2 (d+1)+Nat.clog 2 (limit (Fin n)))*(d+1)) := by positivity
  omega

omit [Fintype I] in
theorem det_lt (R : I → Finset (Fin n)) (s : Finset I) :
    |(gram R s).det| < ((2^spanBits n s.card : ℕ) : ℤ) := by
  have ht := Gram.det_bound (gram R s) _ (gram_bound R s)
  rw [Fintype.card_coe] at ht
  refine ht.trans_lt (Int.ofNat_lt.mpr (lt_of_le_of_lt ?_ (cap_lt _ _)))
  have hw : 1 ≤ limit (Fin n) := le_max_left _ _
  unfold Gram.cap
  exact Nat.mul_le_mul (by rw [Nat.factorial_succ]; exact Nat.le_mul_of_pos_left _ (by omega))
    (Nat.pow_le_pow_right hw (Nat.le_succ _))

omit [Fintype I] in
theorem num_lt (R : I → Finset (Fin n)) (s : Finset I) (i : I) (j : s) :
    |numerator R s i j| < ((2^spanBits n s.card : ℕ) : ℤ) :=
  (numerator_bound R s i j).trans_lt
    (Int.ofNat_lt.mpr ((radius_le _ _).trans_lt (cap_lt n _)))

structure Board (n : ℕ) (I : Type) [DecidableEq I] where
  ids : Array I
  divisor : Word (spanBits n (keys ids).card + 1)
  coeffs : Words (spanBits n (keys ids).card + 1)

def restrictRows (s : Finset I) (m : Matrix I s ℤ) : Matrix s s ℤ :=
  Matrix.of fun i j => m i.val j

def project (n : ℕ) (u : PanelData I (limit (Fin n))) : Board n I :=
  let s := keys u.ids
  let m := matrix I s u.data
  let g := restrictRows s m
  let b := spanBits n s.card
  ⟨u.ids,bias b g.det,saveInts b (m*g.adjugate)⟩

theorem project_eq (u : PanelData I (limit (Fin n))) (R : I → Finset (Fin n))
    (hu : matrix I (keys u.ids) u.data = Sparse.cross R (keys u.ids)) :
    let b := project n u
    readInt b.divisor = (gram R (keys b.ids)).det ∧
      readInts I (keys b.ids) b.coeffs = table R (keys b.ids) := by
  have he (s : Finset I) : restrictRows s (Sparse.cross R s) = gram R s := rfl
  simp only [project,hu,he,table_eq]
  exact ⟨bias_ok _ _ (det_lt R _),read_save _ _ (num_lt R _)⟩

end DyadicRank.Cache
