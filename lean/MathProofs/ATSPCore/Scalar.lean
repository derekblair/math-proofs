import MathProofs.ATSPCore.Boolean
import MathProofs.ATSPCore.Tests

/-! Signed optional costs. An extra wire distinguishes an unavailable
entry from a zero price. Absent entries have a canonical zero payload. -/
namespace ATSPCore.Circuit
open scoped Classical

abbrev Lane (b : ℕ) := Option (Fin (b+1))
abbrev Scalar (b : ℕ) := Lane b → Bool
abbrev UnitNet (b : ℕ) := Net (Lane b ⊕ Lane b) (Lane b)

def packed (b : ℕ) (a : Option ℤ) : Scalar b
  | none => a.isSome
  | some i => decide (digit (a.getD 0) i.val)

def Safe (b : ℕ) (a : Option ℤ) := fits (a.getD 0) b

variable {b : ℕ}

lemma safe_zero (b : ℕ) : fits 0 b := by
  have hp : (0:ℤ) < 2^b := by positivity
  unfold fits
  omega

lemma digit_zero (i : ℕ) : ¬ digit 0 i := by simp [digit,tail]

lemma signed_unique {x y : ℤ} (hx : fits x b) (hy : fits y b)
    (h : ∀ i ≤ b, digit x i ↔ digit y i) : x = y := by
  have eq (i : ℕ) (hi : i ≤ b) : tail x i = tail y i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have neg := (sign hx le_rfl).symm.trans ((h b le_rfl).trans (sign hy le_rfl))
      have bounds (z : ℤ) (hz : fits z b) :
          -1 ≤ tail z b ∧ tail z b < 1 ∧ (tail z b < 0 ↔ z < 0) := by
        unfold tail
        have hp : (0:ℤ) < 2^b := by positivity
        rw [Int.le_ediv_iff_mul_le hp,Int.ediv_lt_iff_lt_mul hp,Int.ediv_lt_iff_lt_mul hp]
        unfold fits at hz
        omega
      have := bounds x hx
      have := bounds y hy
      omega
    | of_succ i hi ih =>
      rw [tail_succ,tail_succ] at ih
      have e := h i (by omega)
      unfold digit at e
      omega
  simpa [tail] using eq 0 (Nat.zero_le _)

lemma packed_inj {x y : Option ℤ} (a : Safe b x) (d : Safe b y)
    (h : packed b x = packed b y) : x = y := by
  have tag := congrFun h none
  cases x <;> cases y <;> simp only [packed,Option.isSome_some,Option.isSome_none] at tag
  · rfl
  · contradiction
  · contradiction
  congr 1
  apply signed_unique a d
  intro i hi
  simpa [packed] using Bool.eq_iff_iff.mp (congrFun h (some ⟨i,Nat.lt_succ_of_le hi⟩))

variable {X : Type} {G : Bank X} {a d : X → Option ℤ}

structure Encoded (G : Bank X) (b : ℕ) (a : X → Option ℤ) where
  safe : ∀ x, Safe b (a x)
  port : ∀ i, G.At (fun x => packed b (a x) i = true)

@[macro_inline] def Encoded.bits (h : Encoded G b a) : TableBits G b (fun x => (a x).getD 0) :=
  ⟨h.safe,fun i hi => (h.port (some ⟨i,Nat.lt_succ_of_le hi⟩)).congr fun _ => by simp [packed]⟩

def lessCost (b : ℕ) := addCost (b+2) (addCost (b+2) 0 1) 1

@[macro_inline] def less (ha : Encoded G b a) (hd : Encoded G b d) :
    Has G (lessCost b) (fun x => (a x).getD 0 < (d x).getD 0) := by
  have p := read_signed (n := b+2) ha.bits.bound ha.bits.read
  have q := read_signed (n := b+2) hd.bits.bound hd.bits.read
  have one : WordBits G 1 (b+2) (fun _ => 1) := fun i _ => Has.lit _ (digit 1 i)
  have t := ((p.add q.inv).add one).negative (w := b+1) (by
    intro x
    have h := ha.bits.bound x
    have g := hd.bits.bound x
    unfold fits at *
    rw [pow_succ]
    omega)
  exact t.convert (by intro x; omega)

def prefer (a d : Option ℤ) :=
  a.isSome = true ∧ (d.isSome = true → a.getD 0 < d.getD 0)

lemma prefer_spec (a d : Option ℤ) :
    Word.better a d = if prefer a d then a else d := by
  cases a <;> cases d <;> simp [Word.better,prefer]
  split
  next h => rw [min_eq_left h.le]
  next h => rw [min_eq_right (le_of_not_gt h)]

def minCost (b : ℕ) := 2*(lessCost b+2)+4

@[macro_inline] def min_bit (ha : Encoded G b a) (hd : Encoded G b d) (i : Lane b) :
    Has G (minCost b) (fun x => packed b (Word.better (a x) (d x)) i = true) := by
  have p : Has G (lessCost b+2) (fun x => prefer (a x) (d x)) := by
    have t := (Has.input (ha.port none)).bin
      ((Has.input (hd.port none)).bin (less ha hd) (fun u v => u → v)) And
    exact (t.convert fun _ => by simp only [packed,prefer]).mono (by omega)
  have m := (p.bin (Has.input (ha.port i)) And).bin (p.neg.bin (Has.input (hd.port i)) And) Or
  refine (m.convert (q := fun x => packed b (Word.better (a x) (d x)) i = true) ?_).mono (by
    unfold minCost; omega)
  intro x
  rw [prefer_spec]
  split <;> tauto

def sumCost (b : ℕ) := addCost (b+1) 0 0 + 2

@[macro_inline] def sum_output (ha : Encoded G b a) (hd : Encoded G b d) (i : Lane b) :
    Has G (sumCost b) (fun x => packed b (Word.combine (a x) (d x)) i = true) := by
  have t := (Has.input (ha.port none)).bin (Has.input (hd.port none)) And
  cases i with
  | none =>
    refine (t.convert (q := fun x => packed b (Word.combine (a x) (d x)) none = true)
      ?_).mono (by unfold sumCost; omega)
    intro x
    cases a x <;> cases d x <;> simp [Word.combine,packed]
  | some i =>
    have p := read_signed (n := b+1) ha.bits.bound ha.bits.read
    have q := read_signed (n := b+1) hd.bits.bound hd.bits.read
    have g := t.bin ((p.add q) i.val i.isLt) And
    refine (g.convert (q := fun x => packed b (Word.combine (a x) (d x)) (some i) = true)
      ?_).mono (by unfold sumCost; omega)
    intro x
    dsimp only
    cases a x <;> cases d x <;> simp [Word.combine,packed,digit_zero]
    exact decide_eq_true_iff.symm

end ATSPCore.Circuit
