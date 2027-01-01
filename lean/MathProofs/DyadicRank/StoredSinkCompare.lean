import MathProofs.DyadicRank.StoredSinkSigned
import MathProofs.DyadicRank.StoredIssueHeader

/-! Replacing the tally preserves the entire returned workspace and
query function. The savings identity compares uniform bounds only.
For a short actual source the wider cursor can cost more per write. -/
noncomputable section
namespace DyadicRank.StoredSink
open Radix
open Batch (bits)
open StoredIssue (Generator counted counted_eq)
open StoredPhysical (save)
open WordSieve (bound)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L : ℕ} {W : Type}

theorem same_reply (b M : ℕ) (F : Generator n p W) (l : ℕ) (u : Bank)
    (q : PrimeTape.Entry) (v : W × Bank × Bank × Bank)
    (hl : (F q v.1).1.code.length ≤ L) (hk : (F q v.1).1.k+1 ≤ L) :
    let P := (F q v.1).1
    let a := feed b M L F l u q v
    let c := counted b M L F l u q v
    a.work = c.work ∧ a.point = c.point ∧
      a.opening+(StoredNumber.prepare L P v.2.1).2+P.code.length*bits (L+1) =
        c.opening+fee L P := by
  obtain ⟨hb,hp,hc⟩ := prepare_eq (F q v.1).1 hl hk v.2.1
  dsimp only
  rw [counted_eq b M F l u q v hl]
  dsimp only [feed,StoredIssue.feed,StoredPhysical.changing]
  rw [hb,hp,hc]
  exact ⟨rfl,rfl,by ac_rfl⟩

theorem savings (n M p Q C j l r G : ℕ) :
    let L := Q*C
    StoredPhysical.charge n M p Q C j l r (price n p L+G) + requests (bound n M p)*(L*bits (L+1)) =
      StoredPhysical.charge n M p Q C j l r (save n p L+G+L*bits (L+1)) := by
  dsimp only [StoredPhysical.charge,price,StoredPhysical.extra]
  ring

end DyadicRank.StoredSink
