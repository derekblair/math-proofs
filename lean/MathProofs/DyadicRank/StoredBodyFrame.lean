import MathProofs.DyadicRank.StoredBodyRound
import MathProofs.DyadicRank.StoredBodyRadix

/-! One screened CRT frame includes the total at index zero. The
remaining coefficients are scaled by the corresponding original
weights in the digit routine, after all contributions have arrived. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredBit.Stream (cursor field)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {s : Shape} (f : Family s) (z : Pattern.Weight s.p s.n) (b : Bank) (w : ℕ)

def feed : Pins.Pairs := fun q =>
  let v := weights q z
  let t := finish (instanceAt f q) v b w
  fun i => (if i = 0 then 1 else v ((i-1)/s.n,(i-1)%s.n),field q w t.1 i)

def frame := scan s ((s.p+2)*s.n+1) (feed f z b w)

theorem position_lt {p n : ℕ} (j : Request p n) : position j < (p+2)*n+1 := by
  cases j with
  | none => exact Nat.succ_pos _
  | some j => exact Nat.succ_lt_succ (offset_lt (key_fit j))

theorem feed_at (q : ℕ) (j : Request s.p s.n) :
    Pins.scaled (feed f z b w) (position j) q =
      result (instanceAt f q) (weights q z) b w j := by
  cases j with
  | none => simp [Pins.scaled,feed,position,result]
  | some j =>
    have hx := (key_fit j).2
    have hd : offset s.n (key j) / s.n = (key j).1 := by
      rw [offset,Nat.mul_comm,Nat.mul_add_div (show 0 < s.n by omega),
        Nat.div_eq_of_lt hx,Nat.add_zero]
    have hm : offset s.n (key j) % s.n = (key j).2 := Nat.mul_add_mod_of_lt hx
    simp only [Pins.scaled,feed,position,Nat.add_one_ne_zero,ite_false,
      Nat.add_sub_cancel,hd,hm,Prod.mk.eta,result]
    rfl

def certified (N : Pattern.Host s.n) :=
  ∀ q ∈ s.screened,
    let c := instanceAt f q
    supplied c ∧ StoredLift.grouped c N z ∧ cursor (c.body ++ blank c) < 2^w ∧
      cursor (c.body ++ blank c)*w ≤ b.size

theorem frame_spec (N : Pattern.Host s.n) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (hw : s.digits ≤ w) (h : certified f z b w N) (j : Request s.p s.n) :
    Pins.read s.radius (frame f z b w) (position j) = (target N z j,wide s) := by
  have ha : |target N z j| ≤ s.radius := by
    refine le_trans ?_ (Int.ofNat_le.mpr (Pattern.radius_le s z hz))
    cases j with
    | none => exact Raw.mass_bound (Raw.maps (Pattern.edges s.p) N true) z
    | some j => exact Raw.mass_bound (Raw.pinned (Raw.maps (Pattern.edges s.p) N true) j.1 j.2) z
  refine (read_eq s (feed f z b w) (position_lt j)).trans
    (congrArg (fun x : ℤ => (x,wide s)) ?_)
  refine signedCRT_exact s.screened s.screen_range.1
    (fun q hq => (s.screened_fit hq).1.ne_zero) s.radius s.screen_range.2.1
    (Pins.scaled (feed f z b w) (position j)) (target N z j) ha ?_
  intro q hq
  let : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
  obtain ⟨hs,hg,hc,hb⟩ := h q hq
  have hq' := (s.screened_fit hq).2.2.trans_le (Nat.pow_le_pow_right (by decide) hw)
  have hf := (finish_spec (instanceAt f q) (weights q z) b hs hq' hc hb).2.2 j
  have ht := StoredLift.graph (instanceAt f q) N hN z hs hg b hq' hc hb j
  exact (feed_at f z b w q j).trans (hf.trans ht)

end DyadicRank.StoredBody
