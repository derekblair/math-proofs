import MathProofs.ATSPCore.Selection
import MathProofs.ATSPCore.Frames

/-! Charge the split, the whole state loop, child calls and arithmetic.
Keep one frame and the first child result during each second call. -/
namespace ATSPCore.Circuit
variable {b n R k q : ℕ}

def frameBits (n R b : ℕ) :=
  maskFee n + (n+1)*splitFee n b + (R+1)*unitCost b + unitCost b

def wordTime (n R b k q : ℕ) :=
  (2*Stream.events R k q-1)*frameBits n R b

def wordSpace (n R b k : ℕ) := (k+1)*frameBits n R b

lemma event_pos (R k q : ℕ) : 1 ≤ Stream.events R k q := by
  cases k <;> rw [Stream.events]
  omega

theorem frame_time (hr : 1 ≤ R) (n b k q : ℕ) :
    let j := q/2
    let a := wordTime n R b k j
    let d := wordTime n R b k (q-j)
    maskFee n + (Stream.nodes q j * splitFee n b +
      q.choose j * ((R+1)*unitCost b + R*(a+d+scalarTicks b))) ≤
        wordTime n R b (k+1) q := by
  let j := q/2
  let z := Stream.nodes q j
  let c := q.choose j
  let f := frameBits n R b
  let x := Stream.events R k j
  let y := Stream.events R k (q-j)
  have hx : 1 ≤ x := event_pos ..
  have hy : 1 ≤ y := event_pos ..
  have upper : (R+1)*unitCost b ≤ f := by unfold f frameBits; omega
  have s : scalarTicks b ≤ f := by unfold f frameBits unitCost; omega
  have m : maskFee n ≤ f := by unfold f frameBits; omega
  have u : splitFee n b ≤ f := by unfold f frameBits; rw [Nat.succ_mul]; omega
  have both : (R+1)*unitCost b + R*((2*x-1)*f+(2*y-1)*f+scalarTicks b) ≤
      R*(2*(x+y)*f) := by
    apply le_trans (b := R*f + R*((2*x-1)*f+(2*y-1)*f+f))
    · exact Nat.add_le_add (upper.trans (le_mul_of_one_le_left (by omega) hr))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left s _))
    rw [← mul_add]
    apply Nat.mul_le_mul_left
    have e : 1 + ((2*x-1)+(2*y-1)+1) = 2*(x+y) := by omega
    exact le_of_eq (by rw [← e]; ring)
  have sum := Nat.add_le_add m (Nat.add_le_add (Nat.mul_le_mul_left z u) (Nat.mul_le_mul_left c both))
  apply sum.trans
  change f+(z*f+c*(R*(2*(x+y)*f))) ≤ (2*(1+z+c*R*(x+y))-1)*f
  have e : 2*(1+z+c*R*(x+y))-1 = 1+2*z+2*(c*R*(x+y)) := by omega
  rw [e]
  nlinarith only [Nat.zero_le (z*f)]

theorem frame_space (hq : q ≤ n) (R b k : ℕ) :
    let s := wordSpace n R b k
    maskFee n + ((q+1)*splitFee n b + ((R+1)*unitCost b +
      (max s s + 2*(b+2)+scalarTicks b))) ≤ wordSpace n R b (k+1) := by
  dsimp only [wordSpace]
  rw [max_self,Nat.succ_mul (k+1)]
  have le := Nat.mul_le_mul_right (splitFee n b) (show q+1 ≤ n+1 by omega)
  unfold frameBits unitCost
  omega

end ATSPCore.Circuit
