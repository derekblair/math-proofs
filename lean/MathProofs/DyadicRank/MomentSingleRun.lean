import MathProofs.DyadicRank.MomentSingleLayout

/-! A polynomial identity over all commutative rings suffices for every
scaled adjoint. The same initialized program bank serves every prime. -/
noncomputable section
namespace DyadicRank.MomentSingle
open Batch (bits)
open Sieve.Pinned Tape.Ram
variable {n p b L q : ℕ}

def Agrees (f : Expr n p) (N : Route.Input n) : Prop :=
  ∀ (R : Type) [CommRing R] (z : Role p × Fin n → R),
    Tape.Formula.value z f = Tape.Formula.value z (circuit N p)

theorem Agrees.scaled {N : Route.Input n} {f : Expr n p} (ha : Agrees f N)
    {R : Type} [CommRing R] (x : Role p × Fin n → R) :
    (fun i => 0 + (Tape.Formula.value (Tape.jet x (Tape.mark x i)) f).snd) =
      ((circuit N p).all x).1 := by
  funext i
  rw [zero_add,Tape.Formula.all_eq,ha _ (Tape.jet x (Tape.mark x i))]

def playOne (L q : ℕ) (f : Expr n p) (x : Role p × Fin n → ℕ) (m : Bank n L p b) :=
  let z := prepareMinus b q
  let y := deliver q (bits (L+1)) z.1 f (beginRun x m)
  (y.1,z.2+y.2)

def body (L b a d : ℕ) :=
  b+2 + (L*deliveredRate b a d + boundary b a d)

set_option maxHeartbeats 800000 in
theorem playOne_spec [Fact q.Prime] (hq : q ≤ 2^b) {N : Route.Input n} {f : Expr n p}
    (ha : Agrees f N) (hs : SimpleFormula f) (hl : f.size ≤ L)
    (x : Role p × Fin n → ZMod q) {m : Bank n L p b} (hm : m.size = L+1) :
    let z := playOne L q f (Tape.Words.regs x) m
    Ready (L+1) x ((circuit N p).all x).1 z.1 ∧ z.2 ≤ body L b (width n L p) (bits (L+1)) := by
  obtain ⟨hn,hc⟩ := prepareMinus_spec hq
  obtain ⟨hy,ht⟩ := deliver_spec hq hn (bits (L+1)) (Batch.lt_two_pow (L+1)) f
    ((peak_le_size f).trans hl) (Nat.lt_succ_of_le hl) (simple_emit L f 0 hs)
    (beginRun_spec hq x (m := m) hm)
  rw [ha.scaled x] at hy
  exact ⟨hy,Nat.add_le_add hc.le (ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ hl) _))⟩

end DyadicRank.MomentSingle
