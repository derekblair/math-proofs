import MathProofs.DyadicRank.StoredNetShiftBuild

/-! The initializers depend on the path through the collision
tree. All leaves share the same relocated suffix and return copy. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredJet (Site Program)
open StoredNumber (Reg)
open StoredPad (space port copyOut positions initRow)
open StoredCut (grow)
open Tape (Code Formula)
open Tape.Formula (File slot)
variable {n m p L : ℕ}

def link (I : Type) (h : ℕ) (P : Program m p) :=
  let d := space m p P.k h
  let a := relocate I h P.code
  let j := target I h (slot (Site m p) P.k 0)
  (a.1 ++ copyOut (slot I d 0) j.1,a.2+j.2)

def linkPrice (m p L : ℕ) := (L*3+1)*(2*StoredPhysical.label m p L)

theorem link_bound (I : Type) (h : ℕ) {P : Program m p} (hp : StoredPad.Fits P L) :
    (link I h P).2 ≤ linkPrice m p L := by
  have hc := (relocate_spec I h P.code).2.trans (Nat.mul_le_mul_right _ hp.2.1)
  dsimp only [link]
  rw [target_eq]
  refine (Nat.add_le_add_right hc (portFee m p P.k)).trans ?_
  exact le_trans (le_of_eq (by ring : L*(3*portFee m p P.k)+portFee m p P.k =
    (L*3+1)*portFee m p P.k)) (Nat.mul_le_mul_left _ (portFee_le m p hp.2.2))

def invoke (P : Program m p) (h : ℕ) (t : Code (File (Site n p) (space m p P.k h)))
    (f : Site m p → Formula (Site n p)) : Program n p :=
  ⟨space m p P.k h,StoredBind.fill _ (initRow P.k f)
    (positions (Fintype.card (Reg m p P.k))) t⟩

theorem invoke_eq (P : Program m p) (h : ℕ) (f : Site m p → Formula (Site n p)) :
    invoke P h (link (Site n p) h P).1 f = StoredPad.call h P f := by
  simp only [invoke,link,(relocate_spec _ _ _).1,target_eq,StoredPad.call]

def wrap (a : Fin n) (P : Program (n+n) p) :=
  let t := link (Site n p) (grow p 2) P
  let z := Shift.build p (Sieve.Pinned.middleInputs n p) fun zs =>
    invoke P (grow p 2) t.1 (StoredPad.inputs a zs)
  (z.1,t.2+z.2)

theorem wrap_eq (a : Fin n) (P : Program (n+n) p) :
    (wrap a P).1 = StoredPad.reduce a P := by
  simp only [wrap,Shift.build_eq,invoke_eq,StoredPad.reduce]

def shiftPrice (p T : ℕ) := T*(2*p*Shift.rate T)

theorem wrap_bound (a : Fin n) (P : Program (n+n) p) {T : ℕ}
    (hp : StoredPad.Fits P L) (hl : (wrap a P).1.code.length ≤ T) (hk : (wrap a P).1.k+1 ≤ T) :
    (wrap a P).2 ≤ linkPrice (n+n) p L + shiftPrice p T := by
  let t := link (Site n p) (grow p 2) P
  let f := fun zs => invoke P (grow p 2) t.1 (StoredPad.inputs a zs)
  have h := Shift.build_bound p (Sieve.Pinned.middleInputs n p) f T hk
  exact Nat.add_le_add (link_bound (Site n p) (grow p 2) hp) (h.trans (Nat.mul_le_mul_right _ hl))

end DyadicRank.StoredNet
