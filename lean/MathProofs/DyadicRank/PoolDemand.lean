import MathProofs.DyadicRank.PoolScope

/-! Minimum free lengths for two ways of combining calls.
Use natural numbers for the specification so an infeasible
simultaneous demand cannot wrap into a small feasible one. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Route (Input)
open Packed (imageCount payloadBits)
open Reservation (request)
variable {n p : ℕ} {N : Input n} {a b : Store n}

structure Need where
  heads : ℕ
  data : ℕ

def demand (N : Input n) (p : ℕ) : Need := ⟨(eligible N p).card,imageCount N p⟩

def peak (d e : Need) : Need := ⟨max d.heads e.heads,max d.data e.data⟩

def simultaneous (d e : Need) : Need := ⟨d.heads+e.heads,d.data+e.data⟩

def Fits (a : Store n) (d : Need) : Prop :=
  a.top.heads.val+d.heads ≤ a.mem.headers.size ∧ a.top.data.val+d.data ≤ a.mem.images.size

theorem fits_demand (a : Store n) (N : Input n) (p : ℕ) :
    Fits a (demand N p) ↔ Room a (request N p) :=
  (room_iff a N p).symm

theorem fits_peak (a : Store n) (d e : Need) :
    Fits a (peak d e) ↔ Fits a d ∧ Fits a e := by
  simp only [Fits,peak]
  omega

theorem Restored.fits (h : Restored a b) (d : Need) : Fits b d ↔ Fits a d := by
  simp only [Fits,h.top,h.heads,h.data]

theorem fits_outer (a : Store n) (N : Input n) (p : ℕ) (d : Need)
    (h : Fits a (simultaneous (demand N p) d)) : Room a (request N p) := by
  apply (fits_demand a N p).mp
  simp only [Fits,simultaneous] at h ⊢
  omega

theorem fits_inner (ha : Valid a) (hr : Room a (request N p)) (d : Need) :
    Fits (issued a N p).bank d ↔ Fits a (simultaneous (demand N p) d) := by
  have hl := issued_live ha hr
  have hc := Forward.covers N p
  have hw := fill_spec ha hr
  have eh : (issued a N p).bank.mem.headers.size = a.mem.headers.size := hw.heads.size
  have ed : (issued a N p).bank.mem.images.size = a.mem.images.size := hw.data.size
  simp only [Fits,hl.stop,hl.last,hc.count,Packed.contents_eq hc,eh,ed,simultaneous,demand,
    Nat.add_assoc]

/-- Restoration of the inner tops is enough to pop the outer
frame from the returned memory. No snapshot of the old store is used. -/
theorem pop_outer (ha : Valid a) (hr : Room a (request N p))
    (h : Restored (issued a N p).bank b) :
    Restored a ⟨b.mem,a.top⟩ := by
  have hl := issued_live ha hr
  have hw := fill_spec ha hr
  refine ⟨rfl,h.heads.trans hw.heads.size,h.data.trans hw.data.size,?_,?_⟩
  · intro i hi
    exact (h.left i (by rw [hl.stop]; omega)).trans (hw.heads.below i hi)
  · intro i hi
    exact (h.right i (by rw [hl.last]; omega)).trans (hw.data.below i hi)

end DyadicRank.Sieve.Pinned.Discovery.Pool
