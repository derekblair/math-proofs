import MathProofs.DyadicRank.MomentPackedLayout

/-! Initialization runs on arbitrary old bits. There is no
requirement for the incoming tags or null pointers to be valid. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Arena (narrow)
open Batch (bits)
open MomentLink (address pointer_address boot)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k : ℕ} {a : Bank}

def selfCode (x : Fin n) := address (some x)
def nullCode (_ : Fin n) := address (n := n) none
def oneCode (_ : Fin n) := narrow (bits n) 1

def start (k n : ℕ) (a : Bank) :=
  let b := seed k (selfCode (n := n)) a
  let c := seed (heads k n) (selfCode (n := n)) b.1
  let d := seed (links k n) (nullCode (n := n)) c.1
  let e := seed (sizes k n) (oneCode (n := n)) d.1
  (e.1,b.2+c.2+d.2+e.2)

theorem start_spec (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (start k n a).1 ∧ see k n (start k n a).1 = boot n ∧
      (start k n a).2 = 4*n*bits n := by
  have hh : k ≤ heads k n := Nat.le_add_right _ _
  have hl : heads k n ≤ links k n := Nat.le_add_right _ _
  have hs : links k n ≤ sizes k n := Nat.le_add_right _ _
  have ht : sizes k n ≤ stop k n := Nat.le_add_right _ _
  obtain ⟨eb,rb,cb⟩ := seed_spec (k := k) (a := a) (selfCode (n := n))
    (show heads k n ≤ a.size by omega)
  obtain ⟨ec,rc,cc⟩ := seed_spec (k := heads k n) (selfCode (n := n))
    ((hs.trans (ht.trans ha)).trans_eq eb.size.symm)
  obtain ⟨ed,rd,cd⟩ := seed_spec (k := links k n) (nullCode (n := n))
    ((ht.trans ha).trans_eq (ec.size.trans eb.size).symm)
  obtain ⟨ee,re,ce⟩ := seed_spec (k := sizes k n) (oneCode (n := n))
    (ha.trans_eq (ed.size.trans (ec.size.trans eb.size)).symm)
  refine ⟨(eb.widen le_rfl (hl.trans (hs.trans ht))).trans
    ((ec.widen hh (hs.trans ht)).trans
      ((ed.widen (hh.trans hl) ht).trans (ee.widen (hh.trans (hl.trans hs)) le_rfl))),?_,?_⟩
  · simp only [start,see,re,keep (n := n) (w := bits n) (k := links k n) ee (Or.inl le_rfl),
      keep (n := n) (w := bits n) (k := heads k n) ee (Or.inl hs),
      keep (n := n) (w := bits n) (k := k) ee (Or.inl (hl.trans hs)),rd,
      keep (n := n) (w := bits n) (k := heads k n) ed (Or.inl le_rfl),
      keep (n := n) (w := bits n) (k := k) ed (Or.inl hl),rc,
      keep (n := n) (w := bits n) (k := k) ec (Or.inl le_rfl),rb]
    have tag : tagged (selfCode (n := n)) = id :=
      funext fun i => congrArg (fun p : MomentLink.Ptr n => p.getD i) (pointer_address (some i))
    have head : linked (selfCode (n := n)) = some := funext fun i => pointer_address (some i)
    have link : linked (nullCode (n := n)) = fun _ => none :=
      funext fun _ => pointer_address (n := n) none
    rw [tag,head,link]
    rfl
  · simp only [start,cb,cc,cd,ce]
    ring

end DyadicRank.MomentPacked
