import MathProofs.DyadicRank.StoredBodyLoad
import MathProofs.DyadicRank.StoredBodyMass
import MathProofs.DyadicRank.StoredBodyColors

/-! Numbering a role and marking its original vertex commute. Transport
a list of roles through the block product rule without any division. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredWalk
open StoredLift (number direction)
variable {p n : ℕ} (q : ℕ) (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n)

theorem number_inv (r : Pattern.Role p) : ((unnumber p).symm r).val = number r := by
  rcases r with _|(_|i) <;> rfl

theorem number_at (i : Fin (p+2)) : number (unnumber p i) = i.val := by
  rw [← number_inv, Equiv.symm_apply_apply]

def mark := Jet.mark (weights z) (slot j)
def markedLoad (a : Fin n) (u : List ℕ) :=
  loadRow p a u (StoredLift.weights q z) (direction (StoredLift.weights q z) j)

theorem mark_at (i : Fin (p+2)) (x : Fin n) :
    (StoredLift.weights q z (i.val,x.val),
      direction (StoredLift.weights q z) j (i.val,x.val)) = castJet q (mark z j (i,x)) := by
  have hw := StoredLift.weights_at q z (unnumber p i) x
  rw [number_at] at hw
  have he : (i.val,x.val) = (number j.1,j.2.val) ↔ (i,x) = slot j := by
    simp only [slot, Prod.mk.injEq, Fin.ext_iff, number_inv]
  unfold direction
  split
  · rename_i h
    rw [← h,hw]
    simp only [castJet,mark,Jet.mark,weights,ite_eq_left (he.mp h)]
  · rename_i h
    simp only [hw,castJet,mark,Jet.mark,weights,ite_eq_right (mt he.mpr h),Int.cast_zero]

theorem bundle_mark (x : Fin n) (is : List (Fin (p+2))) :
    bundle (StoredLift.weights q z) (direction (StoredLift.weights q z) j)
      (is.map fun i => (i.val,x.val)) =
        castJet q (Jet.prod (mark z j) (is.map fun i => (i,x))) := by
  induction is with
  | nil => simp [bundle,StoredLift.product,StoredLift.changeBy,castJet,Jet.prod,Jet.one]
  | cons i is ih =>
    have h := mark_at q z j i x
    obtain ⟨hv,hd⟩ := Prod.mk.inj h
    unfold bundle at ih
    obtain ⟨hy,ht⟩ := Prod.mk.inj ih
    simp only [List.map_cons,bundle,StoredLift.product,StoredLift.changeBy,hv,hd,hy,ht,
      castJet,Jet.prod,Jet.times,Int.cast_mul,Int.cast_add,mul_comm]

theorem endpoint_mark (a x : Fin n) (u : List ℕ) (i : Fin (p+2)) (hi : i.val < 2) :
    markedLoad q z j a u (loc n i.val x.val) = castJet q (mark z j (i,x)) := by
  unfold markedLoad
  rw [load_original a u _ _ i.isLt (by omega) x,StoredLift.members,ite_eq_left hi]
  simpa [bundle,StoredLift.product,StoredLift.changeBy] using mark_at q z j i x

theorem middle_mark (a x : Fin n) {u : List ℕ} (hu : u.length = p)
    (i : Fin p) (hi : i.val < opened u) :
    markedLoad q z j a u (loc n (i.val+2) x.val) =
      castJet q (Jet.prod (mark z j) (tags x (fiber p u i.val))) := by
  unfold markedLoad
  rw [load_original a u _ _ (by omega) (by omega) x,members_eq hu]
  simpa only [List.map_map,Function.comp_def,tags,role] using
    bundle_mark q z j x ((fiber p u i.val).map role)

end DyadicRank.StoredBody
