import MathProofs.HasseJump.CountTargetInput

/-! # Signed scores as differences of binary words

Keep separate positive and negative totals. Equality uses cross addition,
so neither leading zeroes nor a common offset affect the test.
-/

namespace HasseJump.CountProgram.Window.Scores
open Binary (Word value)
open HasseTreedepth Param
open Targets (Weights signed numericEq numericEq_iff pts_numericEq)

abbrev Pair := Word × Word
abbrev Input := ℕ × Weights

def decode (x : Pair) : ℤ := (value x.1 : ℤ) - value x.2

def plus (x y : Pair) : Pair := (Binary.add x.1 y.1,Binary.add x.2 y.2)

def equal (x y : Pair) : Bool :=
  numericEq (Binary.add x.1 y.2) (Binary.add y.1 x.2)

def readWeight (w : Weights) (i j : ℕ) : Pair :=
  let a := Binary.weight w.2 (i,j)
  bif entry w.1 i j then ([],a) else (a,[])

theorem decode_plus (x y : Pair) : decode (plus x y) = decode x + decode y := by
  simp only [decode,plus,Binary.value_add,Nat.cast_add]
  omega

theorem equal_iff (x y : Pair) : equal x y = true ↔ decode x = decode y := by
  rw [equal,numericEq_iff,Binary.value_add,Binary.value_add]
  unfold decode
  omega

theorem decode_read {n : ℕ} (w : Weights) (i j : Fin n) :
    decode (readWeight w i.val j.val) = signed n w (i,j) := by
  simp only [readWeight,signed,Binary.indices]
  cases entry w.1 i.val j.val <;> simp [decode,Binary.value]

def Short (d : ℕ) (x : Pair) := x.1.length ≤ d ∧ x.2.length ≤ d

theorem short_read (w : Weights) (i j : ℕ) : Short (csize w + 2) (readWeight w i j) := by
  have len : (Binary.weight w.2 (i,j)).length ≤ csize w + 2 :=
    (length_le_csize _).trans ((csize_getD_nil _ _).trans
      (Nat.succ_le_succ ((csize_getD_nil _ _).trans (Nat.succ_le_succ (csize_snd_le w)))))
  unfold readWeight
  cases entry w.1 i j <;> simp [Short,len]

theorem short_plus {d : ℕ} {x y : Pair} (a : Short d x) (b : Short d y) :
    Short (d+1) (plus x y) := by
  simp only [Short,plus,Binary.add_length]
  exact ⟨Nat.succ_le_succ (max_le a.1 b.1),Nat.succ_le_succ (max_le a.2 b.2)⟩

theorem short_size {d : ℕ} {x : Pair} (a : Short d x) : csize x ≤ 6*d+3 := by
  have p := csize_bools x.1
  have q := csize_bools x.2
  obtain ⟨u,v⟩ := a
  change csize x.1 + csize x.2 + 1 ≤ _
  omega

variable {M : CostModel} {A : Type} [Code A]

theorem pts_plus {x y : A → Pair} (a : PTS M x) (b : PTS M y) :
    PTS M fun i => plus (x i) (y i) :=
  (Binary.pts_add a.fst' b.fst').pair (Binary.pts_add a.snd' b.snd')

theorem pts_equal : PTS M fun q : Pair × Pair => equal q.1 q.2 :=
  ((Binary.pts_add PTS.fst.fst' PTS.snd.snd').pair
    (Binary.pts_add PTS.snd.fst' PTS.fst.snd')).comp pts_numericEq

theorem pts_read {w : A → Weights} {i j : A → ℕ} (a : PTS M w) (b : PTS M i) (c : PTS M j) :
    PTS M fun x => readWeight (w x) (i x) (j x) := by
  have m := PTS.getD' (PTS.getD' a.snd' b []) c []
  exact PTS.cond' (pts_entry a.fst' b c) ((PTS.const []).pair m) (m.pair (PTS.const []))

end HasseJump.CountProgram.Window.Scores
