import MathProofs.DyadicRank.StoredPhysicalPlay
import MathProofs.DyadicRank.StoredNumberExecute

/-! Run a numbered source and return every adjoint at its computed
site address. The permutation only occurs in the simulation proof. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open Batch (bits)
open Tape (stacked)
open Tape.Words (regs)
open Tape.Formula (slot)
open StoredJet (Site Program)
open StoredNumber (Reg perm translated move startup labelFee)
open StoredFile (capacity ready site)
open StoredBatch.Packed (space)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p k L b q : ℕ} {src : Bank}

def sweep (b q L m : ℕ) (x : Reg n p k → ℕ) (src : Bank) (d : Bank × Bank) :=
  StoredNumber.execute (bits (StoredSource.capacity n p L)) m (bits (capacity n p b L))
    b q (bits (space n p b L)) x src d.1 d.2

set_option maxHeartbeats 2200000 in
theorem sweep_spec [Fact q.Prime] (hq : q ≤ 2^b) (P : Program n p)
    (hp : Tape.Ram.SimpleCode P.code) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (hs : StoredSource.Saved 0 (P.code.length+1) src 0 (translated P).code)
    (x : Reg n p P.k → ZMod q) (d : Bank × Bank) (hd : ready n p b L d) :
    let y := sweep b q L (P.code.length+1) (regs x) src d
    let j := slot (Site n p) P.k 0
    ready n p b L (y.1,y.2.1) ∧ y.2.2 ≤ reserve n p b L + startup n p P.k ∧
      ∀ i : Reg n p P.k, (StoredNumber.read (bits (capacity n p b L)) b y.1 i).1 =
        ((stacked j P.code x).2.1 i).val ∧
        (StoredNumber.read (bits (capacity n p b L)) b y.1 i).2 ≤ site n p b L + labelFee n p P.k := by
  let e := perm n p P.k
  let j := slot (Site n p) P.k 0
  have he : (translated P).code.length = P.code.length := StoredNumber.length _ _
  have ht : StoredSource.Saved 0 ((translated P).code.length+1) src 0 (translated P).code :=
    by rw [he]; exact hs
  have hv := play_spec hq (translated P) (StoredNumber.simple e hp) (he.trans_le hl) hk ht
    (e j) (move e x) d hd
  rw [he] at hv
  obtain ⟨ha,hc,hr⟩ := hv
  obtain ⟨hf,hw,hz⟩ := StoredNumber.execute_eq (bits (StoredSource.capacity n p L))
    (P.code.length+1) (bits (capacity n p b L)) b q (bits (space n p b L)) (regs x) src d.1 d.2
  dsimp only [sweep]
  rw [hf,hw,hz]
  refine ⟨ha,Nat.add_le_add_right hc _,fun i => ?_⟩
  have h := (hr (e i)).1
  have ha' := StoredNumber.adjoint_eq e P.code x j i
  rw [StoredNumber.read_eq]
  exact ⟨h.trans (congrArg ZMod.val ha'),Nat.add_le_add_right (hr (e i)).2 _⟩

end DyadicRank.StoredPhysical
