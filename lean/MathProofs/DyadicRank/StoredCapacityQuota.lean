import MathProofs.DyadicRank.StoredCapacityAux
import MathProofs.DyadicRank.StoredCapacityRun

/-! Quota times explicit rates for the three new banks, covering
the eight internal spans even on the zero-order branch. The rates
retain the logarithmic pointer and register widths. -/
noncomputable section
namespace DyadicRank.StoredCapacity
open Batch (bits bits_mul bits_mono)
open MomentLocal (quota)
open StoredFast (oddBits oddWide)
open WordSieve (bound)
variable {n e p r Q : ℕ}

def bankRate (n e p r b B Q C : ℕ) :=
  let w := StoredRam.address n p (Q*C)
  directoryRate n e + 4*b + 2*StoredDispatch.addr b r +
    (C+1)*StoredSource.width w + (2+p+C)*b +
    (C+1)*StoredBatch.Packed.stride b w + (2+p)*oddWide 2 B

theorem banks_le (hn : n+1 ≤ Q) (he : e ≤ Q) (hr : r^2 ≤ Q) (p b B C : ℕ) :
    StoredArena.capacity n e p b r (Q*C) B ≤ Q*bankRate n e p r b B Q C := by
  let w := StoredRam.address n p (Q*C)
  have hs : (2+p)*n ≤ Q*(2+p) :=
    (Nat.mul_le_mul_left _ (show n ≤ Q by omega)).trans_eq (Nat.mul_comm _ _)
  have hl : Q*C+1 ≤ Q*(C+1) := add_rate le_rfl (show 1 ≤ Q*1 by omega)
  have hv : StoredRam.registers n p (Q*C) ≤ Q*(2+p+C) := add_rate hs le_rfl
  obtain ⟨ha,hp⟩ := work_le hn hr b
  have hu := add_rate (add_rate (directory_le hn he) ha) hp
  have hz := add_rate (add_rate hu (mul_rate hl (StoredSource.width w))) (mul_rate hv b)
  rw [StoredArena.capacity_eq]
  exact add_rate (add_rate hz (mul_rate hl (StoredBatch.Packed.stride b w)))
    (mul_rate hs (oddWide 2 B))

def rate (n e p r M : ℕ) :=
  let B := bound n M p
  let b := oddBits 2 B
  let H := bankRate n e p r b B (quota n e r p) (StoredNet.coefficient n p b)
  max (linkedRate n e) H + packetRate n e + (2+p)*(bits B+1)

def total (n e p r M : ℕ) :=
  let t := plan n e p r M
  t.slab+t.packet+t.output

theorem total_le (n e M : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    total n e p r M ≤ quota n e r p * rate n e p r M := by
  let Q := quota n e r p
  let B := bound n M p
  let b := oddBits 2 B
  obtain ⟨hn,he⟩ := MomentLocal.quota_base n e hr hp
  have hu : r^2 ≤ Q := (MomentGrid.square_le_scale hr hp).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_add_left _ _))
  have hh := banks_le hn he hu p b B (StoredNet.coefficient n p b)
  have hs : (2+p)*n ≤ Q*(2+p) :=
    (Nat.mul_le_mul_left _ (show n ≤ Q by omega)).trans_eq (Nat.mul_comm _ _)
  dsimp only [total]
  rw [plan_eq _ _ _ _ hr]
  exact add_rate (add_rate (max_rate (linked_le hn he) hh) (packet_le hn he))
    (mul_rate hs (bits B+1))

theorem total_bits (n e M : ℕ) (hr : 1 ≤ r) (hp : 3 ≤ p) :
    bits (total n e p r M) ≤ bits (quota n e r p) + bits (rate n e p r M) :=
  (bits_mono (total_le n e M hr hp)).trans (bits_mul _ _)

theorem init_le (a b c : ℕ) :
    let W := bits (a+b+c)
    initFee a + initFee b + initFee c ≤ (a+b+c)*StoredArena.zeroFee W + 3*(W+1) := by
  intro W
  have h (x : ℕ) (hx : x ≤ a+b+c) : initFee x ≤ x*StoredArena.zeroFee W+(W+1) := by
    have hw : bits x ≤ W := bits_mono hx
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold StoredArena.zeroFee; omega))
      (Nat.succ_le_succ hw)
  refine (Nat.add_le_add (Nat.add_le_add (h a (by omega)) (h b (by omega)))
    (h c (by omega))).trans_eq ?_
  ring

end DyadicRank.StoredCapacity
