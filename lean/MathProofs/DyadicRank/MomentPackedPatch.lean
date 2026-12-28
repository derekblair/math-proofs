import MathProofs.DyadicRank.MomentPackedTrail

/-! Update the heads and sizes after traversing the losing list.
Only the two original heads and two sizes have to survive the walk. -/
noncomputable section
namespace DyadicRank.MomentPacked
open Arena (Word narrow)
open Batch (bits)
open MomentLink (Ptr patch)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n k : ℕ} {a : Bank}

def finish (k : ℕ) (i j : Fin n) (p : Ptr n) (v : Word (bits n)) (a : Bank) :=
  let u := putHead k i none a
  let t := putHead k j p u
  let y := putSize k i (narrow (bits n) 0) t
  putSize k j v y

theorem finish_spec (i j : Fin n) (p : Ptr n) (v : Word (bits n)) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (finish k i j p v a) ∧
    see k n (finish k i j p v a) = { see k n a with
      head := Function.update (Function.update (see k n a).head i none) j p
      size := Function.update (Function.update (see k n a).size i (narrow (bits n) 0)) j v } := by
  obtain ⟨e,r⟩ := putHead_spec i none ha
  obtain ⟨f,s⟩ := putHead_spec j p (ha.trans_eq e.size.symm)
  obtain ⟨g,t⟩ := putSize_spec i (narrow (bits n) 0) (ha.trans_eq (f.size.trans e.size).symm)
  obtain ⟨h,u⟩ := putSize_spec j v (ha.trans_eq (g.size.trans (f.size.trans e.size)).symm)
  exact ⟨e.trans (f.trans (g.trans h)),by simp only [finish,u,t,s,r]⟩

abbrev Work := Bank × ℕ × ℕ

def splice (k : ℕ) (i j : Fin n) (a : Bank) : Work :=
  let s := see k n a
  let x := s.size i
  let y := s.size j
  let p := s.head i
  let q := s.head j
  let z := follow k q j x.val p a
  let t := Bits.adc (bits n) x.val y.val 0
  (finish k i j p (narrow (bits n) t.1) z.1,8*bits n+z.2,t.2)

theorem splice_spec (i j : Fin n) (ha : stop k n ≤ a.size) :
    Window k (stop k n) a (splice k i j a).1 ∧
    see k n (splice k i j a).1 = (patch (see k n a) i j).1 ∧
    (splice k i j a).2.1 = 8*bits n+(patch (see k n a) i j).2.1*(2*bits n) ∧
    (splice k i j a).2.2 = (patch (see k n a) i j).2.2 := by
  let s := see k n a
  let v := narrow (bits n) (Bits.adc (bits n) (s.size i).val (s.size j).val 0).1
  obtain ⟨e,r,c⟩ := follow_spec (s.head j) j (s.size i).val (s.head i) ha
  obtain ⟨f,t⟩ := finish_spec i j (s.head i) v (ha.trans_eq e.size.symm)
  refine ⟨e.trans f,?_,congrArg (8*bits n+·) c,rfl⟩
  exact t.trans (by rw [r] <;> rfl)

end DyadicRank.MomentPacked
