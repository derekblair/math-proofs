import MathProofs.DyadicRank.StoredRamRecovery
import MathProofs.DyadicRank.StoredDagLocal

/-! Eliminate the compiler outputs from the measured fee. At most
one scratch word per instruction suffices, including the copy cell. -/
noncomputable section
namespace DyadicRank.StoredRam
open Cache.Slots (transfer)
open Tape.Ram
open StoredJet (Site)
open Sieve.Pinned (circuit)
variable {n p L : ℕ} {N : Fin n → List (Fin n)}

theorem fee_mono (b : ℕ) {a a' l l' s s' : ℕ} (ha : a ≤ a') (hl : l ≤ l') (hs : s ≤ s') :
    fee b a l s ≤ fee b a' l' s' := by
  have hw : width l ≤ width l' := Batch.bits_mono (Nat.succ_le_succ hl)
  dsimp only [fee,stageCost,initRate,writeRate,upRate,downRate,framePort,frameBits,transfer]
  gcongr

def registers (n p L : ℕ) := (2+p)*n+L
def address (n p L : ℕ) := Nat.clog 2 (registers n p L)
def common (n p b L : ℕ) := fee b (address n p L) L (registers n p L)
def each (n p b L : ℕ) := 2*transfer (address n p L) b + Bits.productCost b

theorem register_bound (hl : StoredDag.budget N p ≤ L) :
    Fintype.card (FileOf (StoredDag.program (circuit N p))) ≤ registers n p L := by
  have h := (StoredDag.length_le N p).trans hl
  change (StoredDag.compile (circuit N p)).length ≤ L at h
  rw [StoredDag.compile_length] at h
  change Fintype.card (((Bool ⊕ Fin p) × Fin n) ⊕
    Fin ((StoredDag.keys (circuit N p)).card + 1)) ≤ (2+p)*n+L
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  omega

theorem ports (b : ℕ) (hl : StoredDag.budget N p ≤ L) :
    let P := StoredDag.program (circuit N p)
    opening b P ≤ common n p b L ∧ readCost b P ≤ each n p b L := by
  have hs := register_bound hl
  have ha := Nat.clog_mono_right 2 hs
  refine ⟨fee_mono b ha ((StoredDag.length_le N p).trans hl) hs,?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_left ha b) 1)) _

end DyadicRank.StoredRam
