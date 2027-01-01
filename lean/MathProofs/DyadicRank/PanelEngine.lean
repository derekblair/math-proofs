import MathProofs.DyadicRank.PanelLedger
import MathProofs.DyadicRank.Screen

/-! A uniform reservation for one ballot inverse. Only the binary
trial needs the auxiliary prime, but every trial can reserve its search.
The work recurrence is for arithmetic with shared subproducts. -/
namespace DyadicRank.Bits
open Sparse

theorem wordWidth_mono (W : ℕ) : Monotone (fun d => wordWidth d W) := by
  intro d r h
  have hl : logs d W ≤ logs r W :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.clog_mono_right 2 h) _) _
  exact Nat.clog_mono_right 2 (PrimeTable.monotone (Nat.mul_le_mul (Nat.succ_le_succ h) hl))

end DyadicRank.Bits

namespace DyadicRank.PanelVote

def liftLimit (d : ℕ) := searchLimit (2^Nat.clog 2 d + 18)

def engineWidth (d W : ℕ) :=
  max (Bits.wordWidth d W) (Nat.clog 2 (liftLimit d))

def inverseFee (d W : ℕ) :=
  let b := engineWidth d W
  let N := liftLimit d
  PrimeTable.searchColumns N + (N+1)*(b+1) + Rank48.setupCost b +
    (8*b+148000)*48^(Nat.clog 2 d / 2)*SevenWords.price b

theorem engineWidth_spec (d W : ℕ) :
    Bits.wordWidth d W ≤ engineWidth d W ∧
    Nat.clog 2 (Rank48.auxiliary (2^Original.depth d d)) ≤ engineWidth d W := by
  rw [Original.depth,max_self]
  exact ⟨le_max_left _ _, (Nat.clog_mono_right 2
    (Rank48.auxiliary_spec _).2.2).trans (le_max_right _ _)⟩

/-- At either width, the marking columns, a scan allowance, the
coefficient table and the inverse fit the same reservation. -/
theorem inverseFee_covers (d W b : ℕ) (hb : b ≤ engineWidth d W) :
    let N := liftLimit d
    (PrimeTable.enumerate N).2 + (N+1)*(engineWidth d W+1) + Rank48.setupCost b +
      Quadrants.work b (Original.depth d d) ≤ inverseFee d W := by
  intro N
  have hs : Rank48.setupCost b ≤ Rank48.setupCost (engineWidth d W) := by
    dsimp only [Rank48.setupCost,Bits.productCost]
    gcongr
  have hw := (Nat.le_add_right _ _).trans (Quadrants.total_work b (Nat.clog 2 d))
  rw [Original.depth,max_self]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (PrimeTable.enumerate_eq N).2 le_rfl) hs)
    (hw.trans ?_)
  unfold SevenWords.price Bits.productCost
  gcongr

def voteFee (d W : ℕ) :=
  overhead d (Bits.wordWidth d W) (Nat.clog 2 (W+1)) + (2*d+1)*width d + inverseFee d W

theorem voteFee_mono (W : ℕ) : Monotone (fun d => voteFee d W) := by
  intro d r h
  have hm := Nat.clog_mono_right 2 h
  have hn : liftLimit d ≤ liftLimit r :=
    PrimeTable.monotone (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) hm) 18)
  have hw : PrimeTable.width (liftLimit d) ≤ PrimeTable.width (liftLimit r) :=
    Nat.clog_mono_right 2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hn)))
  have hl := Nat.clog_mono_right 2 hn
  have hx : PrimeTable.searchColumns (liftLimit d) ≤ PrimeTable.searchColumns (liftLimit r) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) (Nat.mul_le_mul (Nat.add_le_add_right hl 2) hn)
  have hu : Bits.wordWidth d W ≤ Bits.wordWidth r W := Bits.wordWidth_mono W h
  have hb : engineWidth d W ≤ engineWidth r W := max_le_max hu hl
  have ht : 48^(Nat.clog 2 d / 2) ≤ (48:ℕ)^(Nat.clog 2 r / 2) :=
    Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right hm)
  have hz : width d ≤ width r := Nat.clog_mono_right 2 (Nat.succ_le_succ h)
  have hi : inverseFee d W ≤ inverseFee r W := by
    dsimp only [inverseFee, Rank48.setupCost, SevenWords.price, Bits.productCost]
    gcongr
  have hu' := Nat.succ_le_succ hu
  have ho : overhead d (Bits.wordWidth d W) (Nat.clog 2 (W+1)) ≤
      overhead r (Bits.wordWidth r W) (Nat.clog 2 (W+1)) :=
    Nat.add_le_add
      (Nat.mul_le_mul h (Nat.mul_le_mul h
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hu'))))
      (Nat.mul_le_mul h (Nat.mul_le_mul h hu'))
  have hc : (2*d+1)*width d ≤ (2*r+1)*width r :=
    Nat.mul_le_mul (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h)) hz
  exact Nat.add_le_add (Nat.add_le_add ho hc) hi

end DyadicRank.PanelVote
