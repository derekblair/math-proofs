import MathProofs.DyadicRank.FlatSupplyReuse

/-! A checked frontier request on a retained bank. Return the end
from the reservation even when the erase cursor stops earlier. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A k m c y : ℕ} {b : Memory A}

def lease (b : Memory A) (k m c : ℕ) : (Option (Word A) × Memory A) × ℕ × ℕ :=
  let r := obtainBank b k m c
  match r.1.1 with
  | none => ((none,b),0,r.2)
  | some e =>
    let u := r.1.2
    let v := erase A k u.data (dirty k e.val b.cap.val)
    ((some e,{u with data := v.1.1}),v.2.1,r.2+v.2.2)

theorem lease_reject (b : Memory A) (hz : 2^A ≤ stop k m c) :
    lease b k m c = ((none,b),0,reserveFee A k m c) := by
  simp only [lease,reject b hz]

theorem Sized.lease_spec (h : Sized b y) (hz : stop k m c < 2^A) :
    let z := stop k m c
    let n := dirty k z b.cap.val
    let r := lease b k m c
    let u := r.1.2
    r.1.1 = some (narrow A z) ∧ Sized u (max y z) ∧ Image k (boot m c).1 u.data ∧
      r.2.1 = n ∧ r.2.2 + b.meter.requests*(A+1) =
        reserveFee A k m c + (u.meter.requests+1)*(A+1) + n*A ∧
      ∀ i < k, i < b.data.size → u.data[i]? = b.data[i]? := by
  have hk : k ≤ base k m c := Nat.le_add_right _ _
  have hd : base k m c ≤ stop k m c := Nat.le_add_right _ _
  obtain ⟨hr,t,ht,g⟩ := h.toReady.obtain_spec hz
  obtain ⟨e,hp,hw⟩ := g.clean h.toReady (hk.trans hd) hz
  have hs := (g.fits.trans_eq g.ready.size.symm).trans_eq e.size.symm
  have hu := (g.sized h).update _ e.size
  have hi := blank_slice (l := k) (n := m*cursorWidth c) le_rfl hd hs hw
  have hj := blank_slice (l := base k m c) (n := c) hk le_rfl hs hw
  simp only [lease,hr,narrow_ok _ _ hz,ht,hp]
  refine ⟨trivial,hu,⟨(boot_spec m c).1,hi,hj⟩,trivial,?_,?_⟩
  · have hc := g.control
    omega
  · intro i hl hh
    exact (e.same i (Or.inl hl)).trans (g.ext.old i hh)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
