import MathProofs.DyadicRank.MomentPackedVisit
import MathProofs.DyadicRank.MomentPackedBoot

/-! Every arc, including a repeated occurrence, receives the
array left by its predecessor. Name changes are paid by the
potential of the list model. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open Route (Input)
open Sieve.Pinned.Discovery (Key)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k : ℕ} {a : Bank}

def sweep (k : ℕ) : Bank → List (Key n) → Work
  | a, [] => (a,0,0)
  | a, e :: es =>
    let v := visit k a e.1 e.2
    let t := sweep k v.1 es
    (t.1,v.2.1+t.2.1,v.2.2+t.2.2)

theorem sweep_spec (es : List (Key n)) (ha : stop k n ≤ a.size) :
    Matches k n es.length a (sweep k a es) (MomentLink.sweep (see k n a) es) := by
  induction es generalizing a with
  | nil => exact ⟨Window.refl _ _ _,rfl,by simp [sweep,MomentLink.sweep],rfl⟩
  | cons x es ih =>
    obtain ⟨e,r,c,d⟩ := visit_spec x.1 x.2 ha
    have h := ih (ha.trans_eq e.size.symm)
    rw [r] at h
    obtain ⟨f,t,u,v⟩ := h
    rw [sweep,MomentLink.sweep,List.length_cons]
    refine ⟨e.trans f,t,?_,congrArg₂ Nat.add d v⟩
    dsimp only
    rw [c,u]
    ring

def scan (k : ℕ) (N : Input n) (a : Bank) : Work :=
  let y := start k n a
  let z := sweep k y.1 (MomentLink.arcs N)
  (z.1,y.2+z.2.1,z.2.2)

def scanProbes (N : Input n) :=
  4*n*bits n + (Arena.entries N*(2*bits n) + 5*(MomentLink.store N).2.2 +
    MomentLink.moves N*(2*bits n))

theorem scan_spec (N : Input n) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (scan k N a).1 ∧
    (see k n (scan k N a).1).tag = MomentLink.name N ∧
    (scan k N a).2 = (scanProbes N,(MomentLink.store N).2.2) := by
  obtain ⟨e,r,c⟩ := start_spec ha
  have h := sweep_spec (MomentLink.arcs N) (ha.trans_eq e.size.symm)
  rw [r,MomentLink.arcs_length,← MomentLink.store] at h
  obtain ⟨f,t,u,v⟩ := h
  obtain ⟨ht,hm,_⟩ := MomentLink.store_spec N
  rw [hm] at u
  exact ⟨e.trans f,(congrArg MomentLink.Banks.tag t).trans ht,
    Prod.ext (congrArg₂ Nat.add c u) v⟩

end DyadicRank.MomentPacked
