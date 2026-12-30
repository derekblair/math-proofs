import MathProofs.DyadicRank.DestinationSweep
import MathProofs.DyadicRank.DestinationRates
import MathProofs.DyadicRank.ForwardEmpty

/-! Charge both packed blocks once. In particular, the zero-arity
branch pays for headers, while an empty directory costs no growth. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Route (Input)
open Packed (imageCount headBits headWidth dataWidth directory_length contents_eq)
open Cache.Slots.Deferred (cursorWidth)
variable {n p : ℕ} {N : Input n} {w : Writer n}

def fee (w : Writer n) := charge (headBits n) w.heads + charge (cursorWidth n) w.data

def output (N : Input n) (p : ℕ) := (sweep (Scratch.padded N p) p).1.sink.out

theorem output_spec (N : Input n) (p : ℕ) :
    Written (output N p) (Forward.order N p) := (sweep_spec N p).2.1

theorem Written.lengths (h : Written w (Forward.order N p)) :
    w.heads.pos.val = (eligible N p).card ∧ w.data.pos.val = imageCount N p := by
  have hc := Forward.covers N p
  exact ⟨h.heads.cursor.trans ((directory_length _ _).trans hc.count),
    h.data.cursor.trans (contents_eq hc)⟩

def surcharge (N : Input n) (p : ℕ) := fee (output N p)

def bound (n e u : ℕ) :=
  (62*cursorWidth n+11)*e + (41*cursorWidth n+11)*u

def limit (N : Input n) (p : ℕ) := bound n (eligible N p).card (imageCount N p)

theorem balance (N : Input n) (p : ℕ) :
    let e := (eligible N p).card
    let u := imageCount N p
    let g := cursorWidth n
    surcharge N p + ((19*g+1)*cursorWidth e + (9*g+1)*cursorWidth u) =
      (2*g+1)*e + (30*g+5)*Growth.capacity e +
      ((3*g+1)*u + (19*g+5)*Growth.capacity u) := by
  have h := output_spec N p
  have hc := Forward.covers N p
  have hh := h.heads.balance (headBits n)
  have hi := h.data.balance (cursorWidth n)
  rw [directory_length,hc.count] at hh
  rw [contents_eq hc] at hi
  refine Eq.trans ?_ ((congrArg₂ (fun x y : ℕ => x+y) hh hi).trans ?_)
  · simp only [surcharge,fee,headBits,headWidth,dataWidth]
    ring
  · simp only [headBits,headWidth,dataWidth]
    ring

theorem surcharge_le (N : Input n) (p : ℕ) : surcharge N p ≤ limit N p := by
  have h := output_spec N p
  have hc := Forward.covers N p
  refine (Nat.add_le_add (h.heads.charge_le (headBits n))
    (h.data.charge_le (cursorWidth n))).trans_eq ?_
  rw [directory_length,hc.count,contents_eq hc]
  unfold limit bound headBits headWidth dataWidth
  ring

theorem empty_fee (he : (eligible N p).card = 0) : surcharge N p = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa only [limit,bound,he,Forward.empty_images he,mul_zero,add_zero] using surcharge_le N p

theorem limit_degree (N : Input n) (hp : 0 < p) :
    limit N p ≤ bound n (walks N / p) (walks N) := by
  obtain ⟨he,hu⟩ := Packed.counts_degree N hp
  exact Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.mul_le_mul_left _ hu)

end DyadicRank.Sieve.Pinned.Discovery.Destination
