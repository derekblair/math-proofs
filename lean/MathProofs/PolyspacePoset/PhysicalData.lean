import MathProofs.PolyspacePoset.PhysicalBounds

/-! The data stack initially contains the strict-order matrix
followed by zeros. Both answer registers are slices of the halted
stack, in the original low-bit-first order. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

variable {n k a w : ℕ}

theorem window_holds (m : Memory) (a k : ℕ) : Holds m a (window m a k) := by
  induction k generalizing a with
  | zero => intro i h; simp [window] at h
  | succ k ih =>
    rw [window]
    rintro (_|i) hi
    · rfl
    · rw [List.getElem_cons_succ,show a+(i+1) = a+1+i by omega]
      exact ih (a+1) i (Nat.lt_of_succ_lt_succ hi)

theorem window_sample (m : Memory) (a k : ℕ) : window m a k = sample m a k := by
  have h := sample_holds (window_holds m a k)
  rw [window_length] at h
  exact h.symm

theorem slice_data (m : Memory) (h : a+w ≤ k) :
    ((dataBits k m).drop a).take w = sample m a w := by
  have d : dataBits k m =
      window m 0 a ++ (window m a w ++ window m (a+w) (k-(a+w))) := by
    rw [← window_add]
    unfold dataBits
    conv => lhs; rw [show k = a+(w+(k-(a+w))) by omega,window_add,Nat.zero_add]
  have p {l r : Strip} {i : ℕ} (e : l.length = i) : (l++r).drop i = r := by
    rw [← e,List.drop_left]
  have q {l r : Strip} {i : ℕ} (e : l.length = i) : (l++r).take i = l := by
    rw [← e,List.take_left]
  rw [d,p (window_length ..),q (window_length ..),window_sample]

def padded (n : ℕ) (x : Fin (n*n) → Bool) : Strip :=
  (List.finRange (n*n)).map x ++ List.replicate (dataLimit n-n*n) false

theorem padded_ok (n : ℕ) (x : Fin (n*n) → Bool) :
    padded n x = dataBits (dataLimit n) (inputBits n x) := by
  have a : n*n ≤ dataLimit n := by unfold dataLimit; omega
  have pre : (List.finRange (n*n)).map x = window (inputBits n x) 0 (n*n) := by
    rw [window_sample,sample]
    apply List.map_congr_left
    intro i _
    simp only [inputBits,extendData,Nat.zero_add,dite_eq_left i.isLt]
  have tail (u j : ℕ) (h : n*n ≤ j) :
      window (inputBits n x) j u = List.replicate u false := by
    induction u generalizing j with
    | zero => rfl
    | succ u ih =>
      have e : inputBits n x j = false := dite_eq_right (Nat.not_lt_of_ge h)
      rw [window,e,ih (j+1) (by omega),List.replicate_succ]
  unfold padded dataBits
  conv => rhs; rw [← Nat.add_sub_of_le a,window_add,Nat.zero_add]
  rw [pre,tail _ _ le_rfl]

def outputs (n : ℕ) [PartialOrder (Point (shape n))] [DecidableLT (Point (shape n))]
    (r : Strip) :=
  let b := outBase n
  let E := extensions (numbered (shape n)).toFinset
  let j := readBinary ((r.drop (b+digits n)).take (n+1))
  r.length = dataLimit n ∧ readBinary ((r.drop b).take (digits n)) = E.card ∧
    (∃ x ∈ E, jumps x = j) ∧ (∀ x ∈ E, j ≤ jumps x)

end PolyspacePoset.Store.Physical
