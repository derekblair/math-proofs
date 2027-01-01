import MathProofs.DyadicRank.StoredStagePrefix

/-! Initialize only the minus-one word and the position register.
The compiler supplies the instruction count through the Code length.
The caller supplies the dirty bank. -/
noncomputable section
namespace DyadicRank.StoredStage
open Arena (narrow narrow_ok)
open Batch (bits)
open Tape (Code)
open Tape.Ram (addrBits prepareMinus prepareMinus_spec)
open StoredBatch.Packed (stride stop load)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {A k b q : ℕ}

def stage (q b A k : ℕ) (ps : Code I) (a : Bank) :=
  let n := ps.length+1
  let z := prepareMinus b q
  stream A k n z.1 ps (narrow (bits n) 0) a z.2

theorem stage_spec [Fact q.Prime] (hq : q ≤ 2^b) (ps : Code I)
    (ha : stop k (ps.length+1) (stride b (addrBits I)) < 2^A) (a : Bank) :
    let n := ps.length+1
    let m := StoredRam.stage q b ps
    stage q b A k ps a =
      ((load A k n m.1 a).1,b+2+fee A n b (addrBits I) ps.length) := by
  let n := ps.length+1
  let i := narrow (bits n) 0
  let z := prepareMinus b q
  let m := StoredRam.stage q b ps
  have hz : i.val = 0 := narrow_ok _ _ (by positivity)
  have hl := (StoredRam.stage_spec hq ps).2.1
  have he := stream_spec ha m.1 z.1 a ps i z.2
    (by rw [hz]; exact hl) (by rw [hz,zero_add])
  have hc : z.2 = b+2 := (prepareMinus_spec hq).2
  have hu : prefixBank A k n m.1 a i.val = a := by rewrite [hz]; rfl
  rw [hu] at he
  exact he.trans (Prod.ext rfl (congrArg (· + fee A n b (addrBits I) ps.length) hc))

end DyadicRank.StoredStage
