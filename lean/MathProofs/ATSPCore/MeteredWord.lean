import MathProofs.ATSPCore.WordFees

/-! Bit-valued midpoint routine. Its transition table consists of
tagged price bits. The control arguments are finite masks and state
indices. No signed integer enters the evaluator. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset
open scoped Classical

variable {V Q : Type} {b n k : ℕ} {w : Word.Step V Q} {M : ℤ}

def encodeStep (b : ℕ) (w : Word.Step V Q) := fun x v y => packed b (w x v y)

lemma safe_of_abs {z : ℤ} (h : |z| < 2^b) : Safe b (some z) := by
  exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

variable [Fintype Q]

lemma child_sum_safe (h : StepBound w M) (pos : 0 ≤ M) (width : (n:ℤ)*M < 2^b)
    {A D : Finset V} (total : A.card + D.card ≤ n)
    (a : A.card ≤ 2^k) (d : D.card ≤ 2^k) (x z y : Q) :
    Safe b (Word.combine (Word.solve w k A x z) (Word.solve w k D z y)) := by
  rw [← Stream.word_eq,← Stream.word_eq]
  cases p : Stream.word w k A x z with
  | none => exact safe_zero b
  | some u =>
    cases q : Stream.word w k D z y with
    | none => exact safe_zero b
    | some v =>
      apply safe_of_abs (z := u+v)
      have size : (A.card:ℤ)+D.card ≤ n := by exact_mod_cast total
      have bound := mul_le_mul_of_nonneg_right size pos
      rw [add_mul] at bound
      exact lt_of_le_of_lt ((abs_add_le ..).trans ((add_le_add (word_bound h a p)
        (word_bound h d q)).trans bound)) width

def evaluate (c : Arithmetic b) (n : ℕ) (T : Q → V → Q → Scalar b) :
    ℕ → Finset V → Q → Q → Run (Scalar b)
  | 0, S, x, y =>
    Run.pre (maskFee n) (maskFee n)
      (if S = ∅ then literal b (if x = y then some 0 else none)
       else fold c S.toList (fun v => ⟨T x v y,b+2,b+2⟩))
  | k+1, S, x, y =>
    Run.pre (maskFee n) (maskFee n)
      (select c n S.toList (S.card/2) (fun A =>
        fold c univ.toList (fun z => joinNet c.plus
          (evaluate c n T k A x z) (evaluate c n T k (S \ A) z y))))

variable [Nonempty Q]

set_option maxHeartbeats 800000 in
theorem evaluation (c : Arithmetic b) (h : StepBound w M) (pos : 0 ≤ M)
    (width : (n:ℤ)*M < 2^b) (S : Finset V) (size : S.card ≤ n)
    (k : ℕ) (levels : S.card ≤ 2^k) (x y : Q) :
    let R := Fintype.card Q
    Models (evaluate c n (encodeStep b w) k S x y) (Word.solve w k S x y)
      (wordTime n R b k S.card) (wordSpace n R b k) := by
  let R := Fintype.card Q
  induction k generalizing x y S with
  | zero =>
    simp only [evaluate,Word.solve,wordTime,wordSpace,Stream.events]
    have q : S.card ≤ 1 := by simpa using levels
    have u : b+2 ≤ unitCost b := by unfold unitCost; omega
    have fr : maskFee n + 3*unitCost b ≤ frameBits n R b := by
      unfold frameBits
      have := Nat.mul_le_mul_right (unitCost b) (show 2 ≤ R+1 by
        have : 0 < R := Fintype.card_pos
        omega)
      omega
    by_cases e : S = ∅
    · simp only [e,ite_true]
      have z : Safe b (if x = y then some 0 else none) := by split <;> exact safe_zero b
      apply ((literal_ok z).pre ..).mono <;> simp only [Nat.reduceMul,Nat.reduceSub,Nat.reduceAdd,
        one_mul] <;> unfold R at fr <;> omega
    simp only [e,ite_false]
    have one := le_antisymm q (card_pos.mpr (nonempty_iff_ne_empty.mpr e))
    have valid (v : V) (_ : v ∈ S) : Safe b (w x v y) := by
      cases p : w x v y with
      | none => exact safe_zero b
      | some z =>
        have le : (1:ℤ) ≤ n := by omega
        exact safe_of_abs (((h _ _ _ _ p).trans (le_mul_of_one_le_left pos le)).trans_lt width)
    have f := fold_bound c S (fun v => literal b (w x v y)) (fun v => w x v y)
      (fun v hv => literal_ok (valid v hv))
    rw [one] at f
    apply (f.pre ..).mono <;> norm_num <;> unfold R at fr <;> omega
  | succ k ih =>
    dsimp only
    rw [evaluate,Word.solve]
    rw [pow_succ] at levels
    let j := S.card/2
    let t := wordTime n R b k j + wordTime n R b k (S.card-j) + scalarTicks b
    let p := max (wordSpace n R b k) (wordSpace n R b k) + 2*(b+2) + scalarTicks b
    let T := encodeStep b w
    let f := fun (A : Finset V) (z : Q) => joinNet c.plus
      (evaluate c n T k A x z) (evaluate c n T k (S \ A) z y)
    let g := fun (A : Finset V) (z : Q) => Word.combine
      (Word.solve w k A x z) (Word.solve w k (S \ A) z y)
    have splitOK (A : Finset V) (sub : A ⊆ S) (eq : A.card = j) (z : Q) :
        Models (f A z) (g A z) t p := by
      have e : (S \ A).card = S.card-j := by rw [card_sdiff_of_subset sub,eq]
      have d : A.card ≤ 2^k := by unfold j at eq; omega
      have r : (S \ A).card ≤ 2^k := by unfold j at e; omega
      have a := ih A (card_le_card sub |>.trans size) d x z
      have b' := ih (S \ A) (by omega) r z y
      dsimp only at a b'
      rw [eq] at a
      rw [e] at b'
      exact a.join b' c.addSize c.sums (child_sum_safe h pos width (by omega) d r x z y)
    have z := select_bound c n S j (fun A => fold c univ.toList (f A))
      (fun A => Word.best univ (g A)) (fun A sub eq =>
        fold_bound c univ (f A) (g A) (fun z _ => splitOK A sub eq z))
    rw [card_univ] at z
    exact (z.pre ..).mono (frame_time Fintype.card_pos ..) (frame_space size ..)

end ATSPCore.Circuit
