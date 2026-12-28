import MathProofs.DyadicRank.FlatSpoolMove

/-! Shift a suffix, write a new payload if present and update
the length at its absolute address. A zero length releases the slot. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Cache.Slots.Deferred (cursorWidth)

def flag (c i w : ℕ) (s : Strip) :=
  setWord (cursorWidth c) (0+i*cursorWidth c) (narrow (cursorWidth c) w) s

theorem flag_spec (c i w : ℕ) (b : Bank) :
    Same b (flag c i w b.toList) (mark 0 c i w b,cursorWidth c) := by
  obtain ⟨he,hs,hc⟩ := setWord_spec (cursorWidth c) (0+i*cursorWidth c)
    (narrow (cursorWidth c) w) b
  rw [Slab.put_probes] at hc
  exact ⟨he,hs,hc⟩

def openGap {w : ℕ} (m c i p z : ℕ) (s : Strip) (x : Word w) :=
  let q := base 0 m c
  let t := up (q+p) (q+(p+w)) s (z-p)
  let v := setWord w (q+p) x t.1
  let f := flag c i w v.1
  (f.1,t.2+v.2+f.2)

theorem openGap_spec {w : ℕ} (m c i p z : ℕ) (b : Bank) (x : Word w) :
    Same b (openGap m c i p z b.toList x) (grow 0 m c i p z b x) := by
  let q := base 0 m c
  let t := right (q+p) (q+(p+w)) b (z-p)
  obtain ⟨he,hs,hc⟩ := up_spec (q+p) (q+(p+w)) b (z-p)
  obtain ⟨hu,hl,hp⟩ := setWord_spec w (q+p) x t.1
  obtain ⟨hr,hm,hf⟩ := flag_spec c i w (Slab.put w (q+p) x t.1).1
  have ht : t.1.size = b.size := hs
  rw [hl,ht] at hf
  rw [ht] at hp
  dsimp only [openGap,grow]
  rw [he,hu]
  exact ⟨hr,hm.trans (hl.trans ht),add_cost (add_cost hc hp) hf⟩

def closeGap (m c i p w z : ℕ) (s : Strip) :=
  let q := base 0 m c
  let t := down (q+(p+w)) (q+p) s (z-(p+w))
  let f := flag c i 0 t.1
  (f.1,t.2+f.2)

theorem closeGap_spec (m c i p w z : ℕ) (b : Bank) :
    Same b (closeGap m c i p w z b.toList) (shrink 0 m c i p w z b) := by
  let q := base 0 m c
  obtain ⟨he,hs,hc⟩ := down_spec (q+(p+w)) (q+p) b (z-(p+w))
  obtain ⟨hr,hl,hp⟩ := flag_spec c i 0 (left (q+(p+w)) (q+p) b (z-(p+w))).1
  rw [hs] at hp
  dsimp only [closeGap,shrink]
  rw [he]
  exact ⟨hr,hl.trans hs,add_cost hc hp⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
