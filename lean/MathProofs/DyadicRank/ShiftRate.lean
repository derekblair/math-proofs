import MathProofs.DyadicRank.ShiftCuts
import MathProofs.DyadicRank.OverlayRate

/-! The length of the bank is fixed by the number of requests.
Charge all selectors and binary copies even for unused bank outputs.
Compare with the full-port schedule and the CRT step at solver widths. -/
namespace DyadicRank.Radix.PrimeTape.Shift
open Arena Cache.Slots.Deferred
variable {b k t : ℕ}

/-- Include the phase bit as well as the bank and both CRT words. -/
def storage (b k t : ℕ) := b*t + 2*k + 1

def units (b k t : ℕ) := t*(14*(b*t)+4*k+4*b+6) + (3*k+5*b+6)

theorem account {qs : List ℕ} (h : ∀ q ∈ qs, q.Prime) (hb : ∀ q ∈ qs, q ≤ 2^b)
    (ht : qs.length = t) (k : ℕ) (old : Word (b*t)) :
    ∃ c, Trace b k (fill b qs old) c ∧ 1 + writeUnits b (b*t) k qs + c = units b k t := by
  refine ⟨_,fill_trace h hb ht k old,?_⟩
  rw [writeUnits_eq h hb,ht]
  unfold leftUnits units
  ring

theorem storage_le (hl : b*t+1 ≤ k) :
    storage b k t ≤ 3*k ∧ storage b k t + (t+cursorWidth t) =
      t*(b+1)+cursorWidth t+2*k+1 := by
  unfold storage
  rw [Nat.mul_succ,Nat.mul_comm t b]
  constructor <;> omega

theorem units_le (hb : 7 ≤ b) (hk : 2*b+1 ≤ k) (hl : b*t+1 ≤ k) :
    units b k t ≤ (20*t+6)*k := by
  have hc : 14*(b*t)+4*k+4*b+6 ≤ 20*k := by omega
  have he : 3*k+5*b+6 ≤ 6*k := by omega
  exact (Nat.add_le_add (Nat.mul_le_mul_left t hc) he).trans_eq (by ring)

theorem below_ports (hb : 7 ≤ b) (hk : 2*b+1 ≤ k) (hl : b*t+1 ≤ k) :
    units b k t < Overlay.units b k t := by
  apply lt_of_le_of_lt (units_le hb hk hl)
  rw [Overlay.units_eq,show (20*t+6)*k = t*(20*k)+6*k by ring]
  have hc : 20*k ≤ 12*k*cursorWidth k+20*k+3*cursorWidth k+b+3 := by omega
  have := Nat.mul_le_mul_left t hc
  omega

theorem fifth (hb : 7 ≤ b) (hk : 2*b+1 ≤ k) (hl : b*t+1 ≤ k) :
    5*units b k t ≤ max 1 t * Radix.fee b k := by
  have hf := Overlay.fee_lower b k
  have hm := Nat.mul_le_mul_right k hb
  have hp : 127*k ≤ Radix.fee b k := by omega
  refine le_trans ?_ (Nat.mul_le_mul_left (max 1 t) hp)
  by_cases ht : t = 1
  · subst t
    simp only [units,one_mul,mul_one,max_self]
    omega
  · have hc : 5*(20*t+6) ≤ max 1 t * 127 := by omega
    calc
      _ ≤ 5*((20*t+6)*k) := Nat.mul_le_mul_left 5 (units_le hb hk hl)
      _ = 5*(20*t+6)*k := by ring
      _ ≤ max 1 t * 127*k := Nat.mul_le_mul_right k hc
      _ = _ := Nat.mul_assoc _ _ _

/-- The search limit is at least 72, including at an empty host. -/
theorem parameters (n M p : ℕ) :
    let b := WordSieve.bits n M p
    let k := WordSieve.wide n M p
    let t := requests (WordSieve.bound n M p)
    7 ≤ b ∧ 2*b+1 ≤ k ∧ b*t+1 ≤ k := by
  intro b k t
  let m := WordSieve.rounds n M p
  let x := m+Route.height n*Sparse.perRow (Fin n)*n
  have hm : 2 ≤ m := Nat.le_add_right _ _
  have hx : 2+1 ≤ x+1 := Nat.succ_le_succ (hm.trans (Nat.le_add_right _ _))
  have hs : searchLimit 2 ≤ searchLimit x := Nat.mul_le_mul
    (Nat.mul_le_mul_left 8 hx) (Nat.succ_le_succ (Nat.clog_mono_right 2 hx))
  have hb : 7 ≤ b := (show 7 ≤ Nat.clog 2 (searchLimit 2) by decide).trans
    (Nat.clog_mono_right 2 hs)
  have hk : 2*b ≤ b*m := (Nat.mul_comm 2 b).le.trans (Nat.mul_le_mul_left b hm)
  exact ⟨hb,Nat.succ_le_succ hk,
    Nat.succ_le_succ (Nat.mul_le_mul_left b (WordSieve.rounds_le n M p))⟩

end DyadicRank.Radix.PrimeTape.Shift
