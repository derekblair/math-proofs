import MathProofs.DyadicRank.ScratchRates
import MathProofs.DyadicRank.GrowthOutput

/-! Survey once between building the index and scanning it for
jobs. Only the reported charge changes on the signed path. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Forward (width)
variable {n p : ℕ}

namespace Discovery.Scratch

def load (N : Input n) (p : ℕ) :=
  let a := Growth.source N p
  let z := sweep (Growth.view a) p 0 1 (Packed.emptyBuilder n (width n))
  let u := Growth.bill p a z.1
  (u.1,u.2+fee n p a.used.val z.2)

theorem load_eq (N : Input n) (p : ℕ) :
    load N p = ((Growth.load N p).1,(Growth.load N p).2+surcharge N p) := by
  have he := sweep_eq N p 0 1 (Packed.emptyBuilder n (width n))
  unfold padded at he
  simp only [load,he,Growth.load,surcharge,(Growth.totals N p).1]

end Discovery.Scratch

def scratchProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  finishGrowth σ M w old (Discovery.Scratch.load N p)

theorem scratchProfile_eq (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :
    scratchProfile σ N M w old = ((growthProfile σ N M w old).1,
      (growthProfile σ N M w old).2+Discovery.Scratch.surcharge N p) := by
  simp only [scratchProfile,Discovery.Scratch.load_eq,growthProfile,finishGrowth,Nat.add_assoc]

theorem scratchProfile_empty (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (h : (eligible N p).card = 0) :
    scratchProfile σ N M w old = (fun _ => 0,Discovery.Forward.price N p + (width n+1) + 1 +
      Discovery.Growth.surcharge N p + Discovery.Scratch.surcharge N p) := by
  simp only [scratchProfile_eq,growthProfile_empty σ N M w old h]

def scratchLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  forwardLimit σ N M p + Discovery.Growth.limit N p + Discovery.Scratch.limit N p

theorem scratchProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := scratchProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + forwardSaving N p ≤ scratchLimit σ N M p := by
  obtain ⟨he,hc⟩ := growthProfile_spec σ o N hn M w hm hw old
  simp only [scratchProfile_eq]
  refine ⟨he,?_⟩
  rw [Nat.add_right_comm]
  exact Nat.add_le_add hc (Discovery.Scratch.surcharge_le N p)

end DyadicRank.Sieve.Pinned
