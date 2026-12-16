import MathProofs.ATSPCore.Ripple

/-! Two signed operands on disjoint ports. The sum keeps the low
bits, including its tag. Comparison reads the widened sign of a difference. -/
namespace ATSPCore.Emit
open Circuit
variable {I O : Type} {b k n m : ℕ}

open Form

abbrev PairIn (b : ℕ) := Lane b ⊕ Lane b

def payload (j : Lane b → I) (i : ℕ) : Form I :=
  port (j (some ⟨min i b,Nat.lt_succ_of_le (min_le_right ..)⟩))

noncomputable def bitPair (a d : Option ℤ) (b : ℕ) : PairIn b → Bool := Sum.elim (packed b a) (packed b d)

lemma read_port {x : I → Bool} {a : Option ℤ} {j : Lane b → I}
    (h : Safe b a) (e : ∀ i, x (j i) = packed b a i) (n : ℕ) :
    Reads x (payload j) (a.getD 0) n 0 := by
  refine ⟨fun i _ => ?_,fun _ _ => le_rfl⟩
  simp only [payload,val,e,packed,decide_eq_true_eq]
  rcases le_total i b with lo|hi
  · rw [min_eq_left lo]
  rw [min_eq_right hi]
  exact (sign h le_rfl).trans (sign h hi).symm

def cheaper (b : ℕ) : Form (PairIn b) :=
  add (add (payload Sum.inl) (fun i => neg (payload Sum.inr i))) one (b+1)

def chooseLeft (b : ℕ) : Form (PairIn b) :=
  both (port (.inl none)) (gate (fun u v => !u || v) (port (.inr none)) (cheaper b))

def minimum (b : ℕ) (i : Lane b) : Form (PairIn b) :=
  either (both (chooseLeft b) (port (.inl i))) (both (neg (chooseLeft b)) (port (.inr i)))

def validPair (b : ℕ) : Form (PairIn b) := both (port (.inl none)) (port (.inr none))

def total (b : ℕ) : Lane b → Form (PairIn b)
  | none => validPair b
  | some i => both (validPair b) (add (payload Sum.inl) (payload Sum.inr) i.val)

variable {a d : Option ℤ}

theorem cheaper_ok (ha : Safe b a) (hd : Safe b d) :
    ((cheaper b).val (bitPair a d b) = true ↔ a.getD 0 < d.getD 0) ∧
    (cheaper b).size ≤ lessCost b := by
  let x := bitPair a d b
  have p := read_port (x := x) (j := Sum.inl) ha (fun _ => rfl) (b+2)
  have q := read_port (x := x) (j := Sum.inr) hd (fun _ => rfl) (b+2)
  have g := (p.add q.inv).add (reads_one x _)
  refine ⟨(g.bit (b+1) (by omega)).trans ?_,g.bound (b+1) (by omega)⟩
  have h : fits (a.getD 0 + (-1-d.getD 0) + 1) (b+1) := by
    unfold Safe fits at *
    rw [pow_succ]
    omega
  rw [sign h le_rfl]
  omega

theorem select_ok (ha : Safe b a) (hd : Safe b d) :
    ((chooseLeft b).val (bitPair a d b) = true ↔ prefer a d) ∧
    (chooseLeft b).size ≤ lessCost b+2 := by
  obtain ⟨e,t⟩ := cheaper_ok ha hd
  constructor
  · simp only [chooseLeft,both,val,Bool.and_eq_true,Bool.or_eq_true,e,prefer]
    simp [bitPair,packed,imp_iff_not_or]
  simp only [chooseLeft,both,size]
  omega

theorem minimum_ok (ha : Safe b a) (hd : Safe b d) (i : Lane b) :
    (minimum b i).val (bitPair a d b) = packed b (Word.better a d) i ∧
    (minimum b i).size ≤ minCost b := by
  obtain ⟨e,t⟩ := select_ok ha hd
  constructor
  · rw [prefer_spec,← e]
    cases h : (chooseLeft b).val (bitPair a d b) <;>
      simp [minimum,either,both,neg,val,h] <;> rfl
  simp only [minimum,either,both,neg,size,minCost]
  omega

theorem total_ok (ha : Safe b a) (hd : Safe b d) (i : Lane b) :
    (total b i).val (bitPair a d b) = packed b (Word.combine a d) i ∧
    (total b i).size ≤ sumCost b := by
  let x := bitPair a d b
  have p := read_port (x := x) (j := Sum.inl) ha (fun _ => rfl) (b+1)
  have q := read_port (x := x) (j := Sum.inr) hd (fun _ => rfl) (b+1)
  cases i with
  | none =>
    constructor
    · cases a <;> cases d <;> rfl
    exact (show 1 ≤ 2 by decide).trans (Nat.le_add_left ..)
  | some i =>
    constructor
    · apply Bool.eq_iff_iff.mpr
      unfold x at p q
      simp only [total,both,val,Bool.and_eq_true,(p.add q).bit i.val i.isLt]
      cases a <;> cases d <;> simp [validPair,both,val,packed,bitPair,Word.combine,digit_zero]
      classical
      exact decide_eq_true_iff.symm
    have := (p.add q).bound i.val i.isLt
    simp only [total,both,validPair,size,sumCost]
    omega

end ATSPCore.Emit
