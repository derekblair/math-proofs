import MathProofs.DyadicRank.CompactGuard

/-! The absent state records overflow. Every step still runs its
adder, substituting zero for each unavailable input word. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Arena (Word narrow narrow_ok)
variable {A : ℕ}

def addr (A x : ℕ) : Option (Word A) :=
  if x < 2^A then some (narrow A x) else none

def addAddr (x y : Option (Word A)) : Option (Word A) × ℕ :=
  let u := x.getD (narrow A 0)
  let v := y.getD (narrow A 0)
  let t := Bits.adc A u.val v.val 0
  (if x.isSome && y.isSome then addr A t.1 else none,t.2)

theorem addAddr_fee (x y : Option (Word A)) : (addAddr x y).2 = A := by
  let u := x.getD (narrow A 0)
  let v := y.getD (narrow A 0)
  exact congrArg Prod.snd (Bits.adc_spec A u.val v.val 0 u.isLt v.isLt (by decide))

theorem addAddr_eq (A x y : ℕ) :
    addAddr (addr A x) (addr A y) = (addr A (x+y),A) := by
  refine Prod.ext ?_ (addAddr_fee (addr A x) (addr A y))
  by_cases hx : x < 2^A
  · by_cases hy : y < 2^A
    · have ex : addr A x = some (narrow A x) := by rw [addr,ite_eq_left hx]
      have ey : addr A y = some (narrow A y) := by rw [addr,ite_eq_left hy]
      rw [ex,ey]
      change addr A (Bits.adc A (narrow A x).val (narrow A y).val 0).1 = addr A (x+y)
      rw [narrow_ok _ _ hx,narrow_ok _ _ hy,Bits.adc_spec A x y 0 hx hy (by decide),add_zero]
    · have hs : ¬ x+y < 2^A := by omega
      simp [addAddr,addr,hy,hs]
  · have hs : ¬ x+y < 2^A := by omega
    simp [addAddr,addr,hx,hs]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
