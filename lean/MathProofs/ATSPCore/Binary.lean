import MathProofs.ATSPCore.RowsOfBits

/-! Little-endian binary parameters. Each shift doubles a saturated
prefix mask and adds the input bit. No large integer register is used. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def number : List Bool → ℕ
  | [] => 0
  | b::l => 2*number l + b.toNat

def prefixBits (n v : ℕ) (i : Fin n) := decide (i.val < v)

def shift (bit : Bool) (r : Fin n → Bool) (i : Fin n) :=
  let k := i.val/2
  let a := r ⟨k,by unfold k; omega⟩
  let d := if i.val = 0 then true else r ⟨k-1,by unfold k; omega⟩
  a || (bit && (if i.val%2 = 0 then d else false))

lemma shift_ok (v : ℕ) (bit : Bool) :
    shift bit (prefixBits n v) = prefixBits n (2*v+bit.toNat) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  cases bit <;> simp [shift,prefixBits] <;> omega

def binary (n : ℕ) : List Bool → Run (Fin n → Bool)
  | [] => ⟨fun _ => false,n,n⟩
  | bit::l => (binary n l).seq (n+1) fun r =>
    ⟨shift bit r,3*n+1,3*n+1⟩

theorem binary_ok (n : ℕ) (l : List Bool) :
    (binary n l).value = prefixBits n (number l) ∧
    (binary n l).ticks = n+l.length*(3*n+1) ∧ (binary n l).peak ≤ 4*n+2 := by
  induction l with
  | nil => simp [binary,prefixBits,number,funext_iff]; omega
  | cons bit l ih =>
    simp only [binary,Run.seq,number,ih.1,shift_ok,ih.2.1,List.length_cons,Nat.succ_mul]
    have := ih.2.2
    constructor <;> first | trivial | constructor <;> omega

/-- A static unary cursor scans from zero to the first unset bit. -/
def scanPrefix (r : Fin n → Bool) (i : ℕ) : ℕ → Run ℕ
  | 0 => ⟨i,1,1⟩
  | k+1 => if h : i < n then
      if r ⟨i,h⟩ then (scanPrefix r (i+1) k).pre 1 1 else ⟨i,1,1⟩
    else ⟨i,1,1⟩

lemma scan_ok (v i k : ℕ) (e : i+k = n) (le : i ≤ v) :
    let r := scanPrefix (prefixBits n v) i k
    r.value = min v n ∧ r.ticks ≤ k+1 ∧ r.peak ≤ k+1 := by
  induction k generalizing i with
  | zero => simp only [scanPrefix]; omega
  | succ k ih =>
    dsimp only
    rw [scanPrefix,dite_eq_left (show i < n by omega)]
    by_cases ok : i < v
    · have h := ih (i+1) (by omega) ok
      simp only [prefixBits,decide_eq_true_eq,ok,ite_true,Run.pre]
      omega
    simp [prefixBits,ok]
    omega

def decode (n : ℕ) (l : List Bool) :=
  (binary n l).seq n fun r => scanPrefix r 0 n

def decodeFee (n m : ℕ) := 4*n+2+m*(3*n+1)

theorem decode_ok (n : ℕ) (l : List Bool) :
    (decode n l).value = min (number l) n ∧
    (decode n l).ticks ≤ decodeFee n l.length ∧ (decode n l).peak ≤ 4*n+2 := by
  obtain ⟨v,t,p⟩ := binary_ok n l
  obtain ⟨e,a,g⟩ := scan_ok (n := n) (number l) 0 n (by omega) (by omega)
  simp only [decode,Run.seq,v,t,decodeFee]
  exact ⟨e,by omega,by omega⟩

end ATSPCore.Meter
