import MathProofs.DyadicRank.FlatImage

/-! The physical scanner reads a directory cell at its absolute
address. No directory or payload is extracted into another array. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank fetch fetch_probes)
variable {m c k i : ℕ} {a : Pool m c} {b : Bank}

def cell (k c : ℕ) (b : Bank) (i : ℕ) :=
  fetch (cursorWidth c) (k+i*cursorWidth c) b

theorem Image.cell_eq (h : Image k a b) (hi : i < m) :
    ((cell k c b i).1.val,(cell k c b i).2) = (a.len i,cursorWidth c) :=
  Prod.ext (congrArg Fin.val (h.table.read (h.fits.addresses hi).1))
    (fetch_probes (cursorWidth c) (k+i*cursorWidth c) b)

def tally (k c : ℕ) (b : Bank) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 =>
    let t := tally k c b j
    let r := cell k c b j
    (t.1+r.1.val,t.2+r.2)

theorem Image.tally_eq (h : Image k a b) (hi : i ≤ m) :
    tally k c b i = (a.pos i,i*cursorWidth c) := by
  induction i with
  | zero => simp only [tally,Pool.pos,Nat.zero_mul]
  | succ j ih =>
    have hl : (cell k c b j).1.val = a.len j := congrArg Prod.fst (h.cell_eq hi)
    have hp : (cell k c b j).2 = cursorWidth c :=
      fetch_probes (cursorWidth c) (k+j*cursorWidth c) b
    simp only [tally,ih (by omega),hl,hp,Pool.pos,Nat.succ_mul]

def findGap (k c : ℕ) (b : Bank) : ℕ → ℕ → ℕ × ℕ
  | 0, j => (j,0)
  | t+1, j =>
    let r := cell k c b j
    if r.1.val = 0 then (j,r.2) else
      let v := findGap k c b t (j+1)
      (v.1,v.2+r.2)

theorem Image.find_eq (h : Image k a b) (t i : ℕ) (ht : i+t ≤ m) :
    findGap k c b t i = search a t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have he := h.table.read (h.fits.addresses (show i < m by omega)).1
    unfold Slab.load at he
    simp only [findGap,cell,he,fetch_probes,search,ih (i+1) (by omega)]

theorem Image.gap_eq (h : Image k a b) :
    findGap k c b m 0 = (a.gap,min (a.gap+1) m * cursorWidth c) :=
  (h.find_eq m 0 (by omega)).trans (gap_spec a).2.2.2

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
