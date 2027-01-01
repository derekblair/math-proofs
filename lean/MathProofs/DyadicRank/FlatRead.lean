import MathProofs.DyadicRank.FlatScan

/-! A successful width test licenses the absolute payload read.
Out-of-range handles require no physical access. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank fetch fetch_probes)
open Arena (Word)
variable {m c k : ℕ} {a : Pool m c} {b : Bank}

def reader (k m c : ℕ) (b : Bank) (i w : ℕ) : Option (Word w) × ℕ :=
  if i < m then
    let r := cell k c b i
    if 0 < w ∧ r.1.val = w then
      let p := tally k c b i
      let t := fetch w (base k m c+p.1) b
      (some t.1,r.2+p.2+t.2)
    else (none,r.2)
  else (none,0)

theorem Image.reader_eq (h : Image k a b) (i w : ℕ) :
    reader k m c b i w = a.reader i w := by
  by_cases hi : i < m
  · have hv : (cell k c b i).1.val = a.len i := congrArg Prod.fst (h.cell_eq hi)
    have hw : (cell k c b i).2 = cursorWidth c :=
      fetch_probes (cursorWidth c) (k+i*cursorWidth c) b
    have hu : (fetch (cursorWidth c) (i*cursorWidth c) a.table).1.val = a.len i := rfl
    simp only [reader,Pool.reader,ite_eq_left hi,hv,hw,hu,h.tally_eq hi.le,Compaction.tally_eq,
      fetch_probes]
    by_cases ht : 0 < w ∧ a.len i = w
    · have hs := (h.fits.addresses hi).2.2.1
      rw [ht.2] at hs
      have he := h.data.read hs
      unfold Slab.load at he
      simp only [ite_eq_left ht,he]
    · simp only [ite_eq_right ht]
  · simp only [reader,Pool.reader,ite_eq_right hi]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
