import MathProofs.DyadicRank.MomentEmitPeak

/-! The highest scratch index and the frame count are independent.
Only the latter must accommodate the full program plus one stop. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Batch (bits)
open Tape.Ram
open Sieve.Pinned
open MomentSingle (Registers Bank slots width opening)
variable {n p b K L : ℕ}

def reserve (n K L p b : ℕ) : Bank n K p b × ℕ :=
  newStore (Registers n K p) b
    (⟨L+1,Batch.lt_two_pow (L+1)⟩ : Arena.Word (bits (L+1)))

theorem reserve_spec (n K L p b : ℕ) :
    (reserve n K L p b).1.size = L+1 ∧
      (reserve n K L p b).2 = opening L b (width n K p) (bits (L+1)) :=
  newStore_spec (Registers n K p) b
    (⟨L+1,Batch.lt_two_pow (L+1)⟩ : Arena.Word (bits (L+1)))

theorem slots_le (n p : ℕ) (h : K ≤ L) : slots n K p ≤ slots n L p :=
  Nat.add_le_add_left (Nat.succ_le_succ h) _

theorem width_le (n p : ℕ) (h : K ≤ L) : width n K p ≤ width n L p := by
  rw [MomentSingle.width_eq,MomentSingle.width_eq]
  exact Nat.clog_mono_right 2 (slots_le n p h)

def footprint (n K L p b : ℕ) :=
  2*slots n K p*b + (L+1)*frameBits b (width n K p) + bits (L+1)

theorem footprint_eq {q : ℕ} {x v : Role p × Fin n → ZMod q}
    {s : Work (Role p × Fin n) K b} (hs : Ready (L+1) x v s) :
    (s.primal.size+s.adj.size)*b + s.mem.size*frameBits b (width n K p) + bits (L+1) =
      footprint n K L p b := by
  obtain ⟨hp,ha,hm⟩ := hs.sizes
  have hc : s.primal.size = slots n K p := hp.trans (by
    simp only [slots,Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin])
  rw [ha,hc,hm,footprint,two_mul]

theorem savings (n p b : ℕ) (h : K ≤ L) :
    footprint n K L p b + (2*(L-K)*b + 3*(L+1)*(width n L p-width n K p)) =
      MomentSingle.space n L p b := by
  have hs : slots n L p = slots n K p + (L-K) := by
    unfold slots
    omega
  have hf : frameBits b (width n L p) =
      frameBits b (width n K p) + 3*(width n L p-width n K p) := by
    have := width_le n p h
    unfold frameBits
    omega
  rw [footprint,MomentSingle.space,hs,hf]
  ring

end DyadicRank.MomentEmit
