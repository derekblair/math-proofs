import MathProofs.DyadicRank.OverlayRun

/-! Storage and bit positions at each boundary of the shared word.
An unread prefix occupies the same high bits on both sides of a call. -/
noncomputable section
namespace DyadicRank.Radix.PrimeTape.Overlay
open Arena Cache.Slots.Deferred
variable {W : Type} {b k B t : ℕ} {f : WorkingOracle W} {w : W}
    {qs : List ℕ} {h : ∀ q ∈ qs, q.Prime}

theorem room_le (hk : b*t+1 ≤ k) (i : ℕ) (hi : i ≤ t) :
    b*(t-i)+1 ≤ room b k i := by
  have := Nat.mul_le_mul_left b hi
  rw [room,Nat.mul_sub_left_distrib]
  omega

theorem cell_lt {q : ℕ} (hp : q.Prime) (hb : q < 2^(b+1)) : q < 2^(2*b) := by
  have hu : 1 ≤ b := by
    cases b with
    | zero => exact False.elim ((Nat.not_lt.mpr hp.two_le) hb)
    | succ => exact Nat.succ_pos _
  exact hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- A nonempty stack has at least one bit per prime in each half.
The cursor is free at zero. -/
theorem controller_bits (e : Layout b k B t f w qs h) :
    cursorWidth t + 2*k ≤ 3*k ∧
    (t*(b+1)+cursorWidth t+2*k) - (cursorWidth t+2*k) = t*(b+1) := by
  have hl : cursorWidth t ≤ t := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := t))
  have ht : t ≤ b*t := by
    by_cases hz : t = 0
    · exact hz.trans_le (Nat.zero_le _)
    have hi : 0 < qs.length := by rw [e.length]; omega
    have hp := (h qs[0] (List.getElem_mem hi)).two_le
    have hc := e.cells 0 hi
    have hb : 0 < b := by
      by_contra! hu
      rw [show b = 0 by omega,mul_zero,pow_zero] at hc
      omega
    exact Nat.le_mul_of_pos_left _ hb
  have := ht.trans e.space
  constructor <;> omega

/-- Dividing either payload by the new low block size exposes
exactly the unread high bits, without moving the surviving cells. -/
theorem fixed_prefix (e : Layout b k B t f w qs h) (i : ℕ) (hi : i < t) :
    upper (room b k i) (imageAt b k B t f w qs h (i+1)) =
      upper (room b k i) (imageAt b k B t f w qs h i) := by
  have hk := (Nat.mul_le_mul_left b (show i+1 ≤ t from hi)).trans e.space
  have hu := (unstack e.cells (hi.trans_eq e.length.symm)).1
  rw [← (read_image e (i+1) hi).1] at hu
  unfold upper at hu
  rw [Nat.div_div_eq_div_mul,← pow_add,← Nat.mul_add,grow hk] at hu
  rw [(read_image e i hi.le).1]
  exact hu

/-- The only dynamic inputs at restart are one cursor word, one
double word and the workspace. The safety argument is erased. -/
def runWord {L : ℕ} (b B : ℕ) (ask : Query W) (j : Word L) (p : Payload W k)
    (hs : Safe b B L ask j.val p) :=
  resume b B L ask j.val p hs

theorem restart_word (e : Layout b k B t f w qs h) (i : ℕ) (hi : i ≤ t) :
    let j := narrow (cursorWidth t) i
    let p := imageAt b k B t f w qs h i
    ∃ hs : Safe b B (cursorWidth t) (unpriced f) j.val p,
      runWord b B (unpriced f) j p hs = liveAt b k B t f w qs h 0 := by
  have ht : t < 2^cursorWidth t := Nat.le_pow_clog (by decide : 1 < 2) (t+1)
  change Returns b B (cursorWidth t) (unpriced f) (narrow (cursorWidth t) i).val
    (imageAt b k B t f w qs h i) (liveAt b k B t f w qs h 0)
  rw [narrow_ok _ _ (hi.trans_lt ht)]
  exact restart e i hi

end DyadicRank.Radix.PrimeTape.Overlay
