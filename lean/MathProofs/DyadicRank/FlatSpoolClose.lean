import MathProofs.DyadicRank.FlatSpoolRead
import MathProofs.DyadicRank.FlatSpoolRelease
import MathProofs.DyadicRank.FlatSupplyHold

/-! Take a stored word and compact the tape. The output
array in the statement is the mathematical view of the written prefix. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
variable {m c i v : ℕ} {b : Bank} {a : Pool m c} {x : Word v}

def checkout (m c : ℕ) (s : Strip) (i w : ℕ) :=
  let t := lookup m c s i w
  let d := release m c s i
  ((t.1,d.1),t.2+d.2)

theorem checkout_spec (h : Image 0 a b) (hx : a.read i v = some x) :
    let t := checkout m c b.toList i v
    t.1.1 = some x ∧ Changed 0 b t.1.2.toArray (a.close i) ∧
      t.2 ≤ price b.size*(readCost c i v + a.retireCost i) ∧
      (∀ j, (a.close i).read i j = none) ∧
      ∀ j, j ≠ i → ∀ w, (a.close i).read j w = a.read j w := by
  obtain ⟨hr,hc⟩ := lookup_spec m c b i v
  obtain ⟨he,_,hp⟩ := release_spec m c b i
  obtain ⟨hy,hd,_,_,hz,ha⟩ := session h.fits hx
  obtain ⟨_,hl,g⟩ := h.retire_eq i
  rw [h.reader_eq,hy] at hr hc
  rw [hl,hd] at hp
  rw [hd] at g
  refine ⟨hr,?_,add_cost hc hp,hz,ha⟩
  dsimp only [checkout]
  rw [he]
  exact g

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
