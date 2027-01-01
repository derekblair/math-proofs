import MathProofs.DyadicRank.MomentPackedPatch

/-! Each arc needs two tag reads. If the names differ, two
size reads precede the splice. Its ten fixed word accesses
including the size reads cost five times the two adder passes. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Batch (bits)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open TileController (below below_spec)
variable {n k : ℕ} {a : Bank}

def visit (k : ℕ) (a : Bank) (x y : Fin n) : Work :=
  let s := see k n a
  let i := s.tag x
  let j := s.tag y
  if i = j then (a,2*bits n,0) else
    let c := below (bits n) (s.size j).val (s.size i).val
    let v := if c.1 then splice k j i a else splice k i j a
    (v.1,4*bits n+v.2.1,c.2+v.2.2)

theorem patch_columns (s : MomentLink.Banks n) (i j : Fin n) :
    (MomentLink.patch s i j).2.2 = bits n :=
  congrArg Prod.snd (Bits.adc_spec _ _ _ 0 (s.size i).isLt (s.size j).isLt (by decide))

def Matches (k n m : ℕ) (a : Bank) (v : Work) (z : MomentLink.Work n) : Prop :=
  Window k (stop k n) a v.1 ∧ see k n v.1 = z.1 ∧
  v.2.1 = m*(2*bits n)+5*z.2.2+z.2.1*(2*bits n) ∧ v.2.2 = z.2.2

theorem joined (i j : Fin n) (ha : stop k n ≤ a.size) :
    let u := splice k i j a
    let z := MomentLink.patch (see k n a) i j
    Matches k n 1 a (u.1,4*bits n+u.2.1,bits n+u.2.2) (z.1,z.2.1,bits n+z.2.2) := by
  obtain ⟨e,r,c,d⟩ := splice_spec i j ha
  refine ⟨e,r,?_,congrArg (bits n+·) d⟩
  change 4*bits n+(splice k i j a).2.1 = 1*(2*bits n)+
    5*(bits n+(MomentLink.patch (see k n a) i j).2.2)+(MomentLink.patch (see k n a) i j).2.1*(2*bits n)
  rw [c,patch_columns]
  ring

theorem visit_spec (x y : Fin n) (ha : stop k n ≤ a.size) :
    Matches k n 1 a (visit k a x y) (MomentLink.visit (see k n a) x y) := by
  by_cases h : (see k n a).tag x = (see k n a).tag y
  · simp only [visit,MomentLink.visit,ite_eq_left h]
    exact ⟨Window.refl _ _ _,rfl,by simp,rfl⟩
  · have he := below_spec _ _ _ ((see k n a).size ((see k n a).tag y)).isLt
      ((see k n a).size ((see k n a).tag x)).isLt
    simp only [visit,MomentLink.visit,ite_eq_right h,he]
    split
    · exact joined _ _ ha
    · exact joined _ _ ha

end DyadicRank.MomentPacked
