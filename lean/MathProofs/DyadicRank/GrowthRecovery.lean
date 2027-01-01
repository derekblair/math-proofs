import MathProofs.DyadicRank.GrowthRates
import MathProofs.DyadicRank.ForwardOutput

/-! One index feeds the packed sweep. Carry a separate, one-time
growth fee through the same template guard and signed prime loop. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Forward (width)
variable {n p : ℕ}

namespace Discovery.Growth

def bill (p : ℕ) (a : Source n) (r : Neighbor.Run n (width n)) :=
  (Forward.bill p a.raw a.used.val r,fee n a.used.val a.block.meter)

def load (N : Input n) (p : ℕ) :=
  let a := source N p
  let r := Neighbor.sweep (view a) p 0 1 (Packed.emptyBuilder n (width n))
  bill p a r

theorem load_eq (N : Input n) (p : ℕ) :
    load N p = (Forward.load N p,surcharge N p) := by
  have h := source_spec N p
  refine Prod.ext ?_ rfl
  simp only [load,bill,Forward.load,sweep_eq,h.raw,h.used]

end Discovery.Growth

def finishGrowth (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p))
    (a : (Discovery.Packed.Builder n (width n) × ℕ) × ℕ) :=
  let y := finishForward σ M w old a.1
  (y.1,y.2+a.2)

def growthProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  finishGrowth σ M w old (Discovery.Growth.load N p)

theorem growthProfile_eq (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    growthProfile σ N M w old = ((forwardProfile σ N M w old).1,
      (forwardProfile σ N M w old).2+Discovery.Growth.surcharge N p) := by
  simp only [growthProfile,finishGrowth,Discovery.Growth.load_eq,forwardProfile]

theorem growthProfile_empty (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (h : (eligible N p).card = 0) :
    growthProfile σ N M w old = (fun _ => 0,
      Discovery.Forward.price N p + (width n+1) + 1 + Discovery.Growth.surcharge N p) := by
  simp only [growthProfile_eq,forwardProfile_empty σ N M w old h]

theorem growthProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := growthProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + forwardSaving N p ≤ forwardLimit σ N M p + Discovery.Growth.limit N p := by
  obtain ⟨he,hc⟩ := forwardProfile_spec σ o N hn M w hm hw old
  simp only [growthProfile_eq]
  refine ⟨he,?_⟩
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc (Discovery.Growth.surcharge_le N p)

end DyadicRank.Sieve.Pinned
