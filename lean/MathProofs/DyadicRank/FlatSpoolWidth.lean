import MathProofs.DyadicRank.FlatSpoolFinite

/-! A cap needs no prefilled bit array. The last address
acts as a boundary marker for a head returning from a full scan. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Cache.Slots.Deferred (cursorWidth)
variable {ops : List Op} {A B : ℕ}

theorem finiteTape (ho : positive ops) (ha : B+1 = 2^A) :
    let u := finiteRun A ⟨0,0,[]⟩ ops
    u.1.2.tape.length ≤ B ∧ u.2 ≤ ops.length*capRate B A ops.length ∧
      (u.1.1 = true ↔ cursorWidth (footprint ops) ≤ A) ∧
      (u.1.1 = true → u.1.2 = (runTape ops).1 ∧ u.1.2.tape.length = footprint ops ∧
        u.2 ≤ tapeLimit ops + ops.length*reserveFee A 0 ops.length 0) := by
  have h : Valid (beginAt #[]) start := initial_valid #[]
  obtain ⟨hl,hc,ht,hr⟩ := finiteRun_spec h ho (Nat.zero_le _) ha ops.length (Nat.zero_add _).le
  have hs := (from_zero ho).1
  rw [hs] at ht
  refine ⟨hl,hc,ht.trans ?_,?_⟩
  · constructor
    · intro he
      exact Nat.clog_le_of_le_pow ((Nat.succ_le_succ he).trans_eq ha)
    · intro he
      have hf := (Packed.vertex_fit (footprint ops)).trans_le
        (Nat.pow_le_pow_right (by decide) he)
      rw [← ha] at hf
      exact Nat.le_of_lt_succ hf
  · intro he
    obtain ⟨hx,hp⟩ := hr he
    obtain ⟨_,hk,hq⟩ := runTape_spec ho
    exact ⟨hx,(congrArg (fun a : Deck => a.tape.length) hx).trans hk,
      hp.trans (Nat.add_le_add_right hq _)⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
