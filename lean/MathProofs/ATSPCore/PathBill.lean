import MathProofs.ATSPCore.MeteredWord

/-! Specialization to the actual path-cover machine, for a supplied
encoded transition table. The time multiplier connects to the
existing visits count without changing its exponential base. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset Packing
open scoped Classical
variable {V I : Type} [Fintype V] {b k : ℕ} {N : Network V I}

def pathWidth (n b : ℕ) := n+b
def pathFrame (n b : ℕ) := frameBits n ((n+1)*(n+1)) (pathWidth n b)
def pathFactor (n b : ℕ) := 2*(2+2*n)*pathFrame n b

lemma headroom (n b : ℕ) : (n:ℤ)*2^b < 2^pathWidth n b := by
  have e : (n:ℤ) < 2^n := by exact_mod_cast Nat.lt_two_pow_self
  rw [pathWidth,pow_add]
  exact mul_lt_mul_of_pos_right e (by positivity)

lemma state_limit (P : Parts V) :
    let n := Fintype.card V
    Fintype.card (State P.exits.toList P.letters) ≤ (n+1)*(n+1) := by
  apply (state_bound ..).trans
  rw [length_toList]
  exact Nat.mul_le_mul (Nat.succ_le_succ (card_le_univ _)) (Nat.succ_le_succ (card_le_univ _))

def pricePaths (P : Parts V) (B : Finset (V × V)) (N : Network V I)
    (c : Arithmetic (pathWidth (Fintype.card V) b)) (k : ℕ) :=
  evaluate c (Fintype.card V) (encodeStep _ (step N P.sinks B)) k P.letters
    (beginState P.exits.toList P.letters) (endState P.exits.toList P.letters)

theorem path_bill (h : Bounded N (2^b)) (P : Parts V) (B : Finset (V × V))
    (c : Arithmetic (pathWidth (Fintype.card V) b)) (size : P.letters.card ≤ 2^k) :
    let n := Fintype.card V
    Models (pricePaths P B N c k) (Stream.pathCost N P B k)
      (visits P k * pathFactor n b) ((k+1)*pathFrame n b) := by
  let n := Fintype.card V
  let R := Fintype.card (State P.exits.toList P.letters)
  let w := pathWidth n b
  have inst : Nonempty (State P.exits.toList P.letters) := ⟨beginState ..⟩
  have fr : frameBits n R w ≤ pathFrame n b := by
    unfold pathFrame frameBits
    exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (state_limit P))) _) _
  dsimp only [Stream.pathCost]
  rw [Stream.word_eq]
  apply (evaluation c (packing_bound h P.sinks B) h.1 (headroom n b)
    P.letters (card_le_univ _) k size (beginState P.exits.toList _) (endState ..)).mono
  · have ev := Stream.events_bound (B := R) (n := n) Fintype.card_pos k P.letters.card
      (card_le_univ _)
    have le : 2*Stream.events R k P.letters.card-1 ≤
        2*((2+2*n)*visits P k) := by
      change _ ≤ 2*((2+2*n)*Word.calls R k P.letters.card)
      omega
    apply (Nat.mul_le_mul le fr).trans_eq
    unfold pathFactor
    ring
  exact Nat.mul_le_mul_left _ fr

theorem path_decision (h : Bounded N (2^b)) (P : Parts V) {B : Finset (V × V)}
    (proper : Proper P B) (c : Arithmetic (pathWidth (Fintype.card V) b))
    (size : P.letters.card ≤ 2^k) (d : ℤ) :
    (∃ z, Safe (pathWidth (Fintype.card V) b) z ∧
      (pricePaths P B N c k).value = packed _ z ∧ Word.Le z d) ↔ Routed N P B d := by
  have a := path_bill h P B c size
  have eq : Word.Le (Stream.pathCost N P B k) d ↔ Routed N P B d := by
    unfold Stream.pathCost
    rw [Stream.word_eq]
    exact solve_iff N P B (es := P.exits.toList) ⟨nodup_toList _,by simp⟩ proper k size d
  rw [← eq]
  constructor
  · rintro ⟨z,hz,e,hc⟩
    exact (packed_inj hz a.safe (e.symm.trans a.value)) ▸ hc
  exact fun hx => ⟨_,a.safe,a.value,hx⟩

end ATSPCore.Circuit
