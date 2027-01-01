import MathProofs.DyadicRank.StoredTranslatePlay

/-! One command stream from the issued code to the finished adjoints.
Use the given plan throughout, even across the two controller passes.
The result exposes the source, file and frame images for further use. -/
noncomputable section
namespace DyadicRank.StoredTranslate
open Batch (bits lt_two_pow)
open StoredArena (lengths)
open StoredReserve (Files Program Image absolute absolute_spec plan)
open StoredNumber (Reg)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n e p b r B k L : ℕ}

def run (e b r B q : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (u : Reg n p P.k → ℕ) :
    Program (lengths n e p b r L B) Unit :=
  chain (load e b r B q P hl hk) fun _ => play e b r B q P hl hk u

def allowance (A e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :=
  price A n p P.k b (P.code.length+1) + cost A e b r B P hl hk

/-- Per-opening price at m records, N registers and a address bits. -/
def transfers (A b m N a : ℕ) :=
  let S := StoredReserve.accessFee A 8 4 (StoredSource.width a)
  let R := StoredReserve.accessFee A 8 5 b
  let T := StoredReserve.accessFee A 8 6 (StoredBatch.Packed.stride b a)
  m*(2*S+T) + (N*R + (m*(2*T+3*R) + (N*R + (m+1)*(T+6*R))))

def uniform (A n p b L : ℕ) :=
  transfers A b (L+1) (StoredRam.registers n p L) (StoredRam.address n p L)

set_option maxHeartbeats 1200000 in
theorem allowance_le (A e b r B : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    allowance A e b r B P hl hk ≤ uniform A n p b L := by
  have ha := StoredSink.width_le n p hk
  have hn : Fintype.card (Reg n p P.k) ≤ StoredRam.registers n p L := by
    rw [StoredNumber.card,StoredRam.registers]
    exact Nat.add_le_add_left hk _
  change transfers A b (P.code.length+1) (Fintype.card (Reg n p P.k))
    (StoredNumber.width n p P.k) ≤ uniform A n p b L
  dsimp only [uniform,transfers,StoredReserve.accessFee,StoredHit.port,StoredSource.width,
    StoredBatch.Packed.stride]
  gcongr

set_option maxHeartbeats 3000000 in
theorem run_local (A e b r B q : ℕ) (P : StoredJet.Program n p)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (hp : Tape.Ram.SimpleCode P.code)
    (u : Reg n p P.k → ℕ) (f : Files (lengths n e p b r L B))
    (hf : StoredSource.capacity n p L ≤ (f (source n e p b r L B)).size) :
    let x := player e b r B P hl hk
    let s := source n e p b r L B
    let y := StoredSink.prepare L P (f s)
    let z := StoredPhysical.sweep b q L y.pos.val u y.bank (f x.regs.slot,f x.tape.slot)
    Runs A f (run e b r B q P hl hk u) ()
      (x.mount (Function.update f s y.bank) z.1 z.2.1) (allowance A e b r B P hl hk) := by
  intro x s y z
  let f' := Function.update f s y.bank
  let a := (StoredOnce.stage (Reg n p P.k) (bits (StoredSource.capacity n p L))
    y.pos.val q b x.G 0 y.bank (f x.tape.slot)).1
  have hs : x.regs.slot ≠ s := by intro h; have he : (5 : ℕ) = 4 := congrArg Fin.val h; omega
  have hload : Runs A f (load e b r B q P hl hk) () (Function.update f' x.tape.slot a)
      (price A n p P.k b (P.code.length+1)) :=
    ⟨_,le_rfl,load_run A e b r B q P hl hk hp f hf⟩
  have hplay := play_run A e b r B q P hl hk u f' a
  have hm : y.pos.val = P.code.length+1 := (StoredSink.prepare_eq P hl hk (f s)).2.1
  have hr : f' x.regs.slot = f x.regs.slot := by
    simp only [f',Function.update_of_ne hs]
  dsimp only [run,allowance]
  refine Runs.thenDo hload ?_
  dsimp only [z,a]
  rw [hm]
  dsimp only [a] at hplay
  rw [hm] at hplay
  have hh : f' (player e b r B P hl hk).regs.slot = f x.regs.slot := hr
  rw [hh] at hplay
  exact hplay

set_option maxHeartbeats 3000000 in
theorem run_spec {P : StoredJet.Program n p} {es : List (StoredPulse.Event n p)}
    {f : Files (lengths n e p b r L B)} {d : Bank}
    (h : Image k (lengths n e p b r L B) f d)
    (hd : k+(lengths n e p b r L B).sum ≤ d.size)
    (q : ℕ) (he : StoredChoice.Emits es P)
    (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) (hp : Tape.Ram.SimpleCode P.code)
    (u : Reg n p P.k → ℕ) :
    let ws := lengths n e p b r L B
    let A := bits d.size
    let x := player e b r B P hl hk
    let s := source n e p b r L B
    let y := StoredChoice.write P.k L es (f s)
    let z := StoredPhysical.sweep b q L y.pos.val u y.bank (f x.regs.slot,f x.tape.slot)
    let v := absolute (plan A ws (addr A k)).spans (run e b r B q P hl hk u) d
    Image k ws (x.mount (Function.update f s y.bank) z.1 z.2.1) v.2.1 ∧
      Window k (k+ws.sum) d v.2.1 ∧
      v.2.2 ≤ allowance A e b r B P hl hk := by
  have hs : StoredSource.capacity n p L ≤ (f (source n e p b r L B)).size :=
    (h.size (source n e p b r L B)).ge
  obtain ⟨c,hc,hv⟩ := run_local (bits d.size) e b r B q P hl hk hp u f hs
  obtain ⟨_,hi,hw,ht⟩ := absolute_spec (hd.trans_lt (lt_two_pow _)) (run e b r B q P hl hk u) h
  rw [hv] at hi ht
  dsimp only
  rw [he.write_eq]
  exact ⟨hi,hw,ht.trans_le hc⟩

end DyadicRank.StoredTranslate
