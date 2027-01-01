import MathProofs.DyadicRank.StoredBodyRound
import MathProofs.DyadicRank.StoredBitServe

/-! One screened CRT frame includes the total at index zero. The
remaining coefficients are scaled by the corresponding original
weights in the digit routine, after all contributions have arrived. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredBit.Stream (cursor field)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {s : Shape} (f : Family s) (z : Pattern.Weight s.p s.n) (b : Bank)

def feed : Pins.Pairs := fun q =>
  let v := weights q z
  let t := finish (instanceAt f q) v b s.machine.word
  fun i => (if i = 0 then 1 else v ((i-1)/s.n,(i-1)%s.n),field q s.machine.word t.1 i)

def frame := s.pinScan ((s.p+2)*s.n+1) (feed f z b)

theorem position_lt {p n : ℕ} (j : Request p n) : position j < (p+2)*n+1 := by
  cases j with
  | none => exact Nat.succ_pos _
  | some j => exact Nat.succ_lt_succ (offset_lt (key_fit j))

theorem feed_at (q : ℕ) (j : Request s.p s.n) :
    Pins.scaled (feed f z b) (position j) q =
      result (instanceAt f q) (weights q z) b s.machine.word j := by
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

def certified (N : Pattern.Host s.n) :=
  ∀ q ∈ s.screened,
    let c := instanceAt f q
    supplied c ∧ grouped c N z ∧ cursor (c.body ++ blank c) ≤ s.cells ∧
      cursor (c.body ++ blank c)*s.machine.word ≤ b.size

theorem frame_spec (N : Pattern.Host s.n) (hN : ∀ x, x ∉ N x)
    (hz : ∀ j, (z j).natAbs ≤ s.M) (h : certified f z b N) (j : Request s.p s.n) :
    Pins.read s.radius (frame f z b) (position j) = (target N z j,s.machine.word) := by
  have ha : |target N z j| ≤ s.radius := by
    refine le_trans ?_ (Int.ofNat_le.mpr (Pattern.radius_le s z hz))
    cases j with
    | none => exact Raw.mass_bound (Raw.maps (Pattern.edges s.p) N true) z
    | some j => exact Raw.mass_bound (Raw.pinned (Raw.maps (Pattern.edges s.p) N true) j.1 j.2) z
  rw [frame,s.pinRead_eq _ (position_lt j)]
  refine Prod.ext ?_ rfl
  refine signedCRT_exact _ _ (fun q hq => (s.screened_fit hq).1.ne_zero)
    _ s.screen_range.2.1 _ _ ha ?_
  intro q hq
  let : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
  obtain ⟨hs,hg,hc,hb⟩ := h q hq
  obtain ⟨hw,he⟩ := s.word_fit hq
  rw [feed_at,(finish_spec _ _ b hs hw (hc.trans_lt he) hb).2.2 j]
  exact graph _ N hN z hs hg b hw (hc.trans_lt he) hb j

end DyadicRank.StoredBody
