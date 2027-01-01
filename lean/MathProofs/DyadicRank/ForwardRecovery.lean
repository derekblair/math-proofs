import MathProofs.DyadicRank.ForwardSize
import MathProofs.DyadicRank.ForwardEmpty
import MathProofs.DyadicRank.PackedRecovery

/-! A first borrow gates compilation, frame allocation and the entire
prime loop. The successful branch reuses the already packed arrays. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
open Route (Input)
open Discovery.Forward (width sizeFee)
open Discovery.Packed (imageCount)
open Discovery.Template (program)
open Radix.PrimeTape (retreat retreat_zero retreat_succ)
variable {n p : ℕ}

/-- Share the guard and the live prime loop across index implementations. -/
def finishSized (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p))
    (read : List (Discovery.Template.Block p) → PairSweep n p (primeWidth (WordSieve.bound n M p)))
    (peak : Arena.Word (width n)) (fee initial : ℕ) :=
  let cost := initial + (width n+1)
  match (retreat peak).1 with
  | none => (fun _ : Role p × Fin n => (0 : ℤ),cost+fee)
  | some d =>
    let code := program p
    let t := Discovery.Forward.frameSize (n := n) code d
    runSized σ M w old code (read code) t.1 fee (cost+t.2)

def finishForward (σ : PrimeTable.Screening) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (a : Discovery.Packed.Builder n (width n) × ℕ) :=
  let b := primeWidth (WordSieve.bound n M p)
  finishSized σ M w old (fun code => Discovery.Packed.pass b code a.1.table)
    a.1.peak a.1.fee a.2

def forwardProfile (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  finishForward σ M w old (Discovery.Forward.load N p)

def forwardSaving (N : Input n) (p : ℕ) :=
  (stackWidth n p - width n)*(imageCount N p+2*(eligible N p).card)

def forwardSetup (N : Input n) (p u : ℕ) :=
  Discovery.Forward.budget N p + (width n+1) +
    sizeFee (width n) (stackWidth n p) (min n u)

def forwardLimit (σ : PrimeTable.Screening) (N : Input n) (M p : ℕ) :=
  if (eligible N p).card = 0 then Discovery.Forward.budget N p + (width n+1) + 1
  else tableLimit σ N M p (forwardSetup N p (imageCount N p))

theorem forwardProfile_empty (σ : PrimeTable.Screening) (N : Input n) (M : ℕ) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) (h : (eligible N p).card = 0) :
    forwardProfile σ N M w old =
      (fun _ => 0,Discovery.Forward.price N p + (width n+1) + 1) := by
  have he := (Discovery.Forward.empty_iff N p).mpr h
  simp only [forwardProfile,finishForward,finishSized,retreat_zero _ he,(Discovery.Forward.loaded N p).2.2.2,
    (Discovery.Forward.empty_load h).2.2]

set_option maxHeartbeats 800000 in
theorem forwardProfile_spec (σ : PrimeTable.Screening) (o : Order (Fin n))
    (N : Input n) (hn : ∀ x, x ∉ N x) (M : ℕ) (w : Rows n p)
    (hm : 1 ≤ M) (hw : ∀ j, small M (w j)) (old : InitialBank (WordSieve.bound n M p)) :
    let y := forwardProfile σ N M w old
    y.1 = (fun j => entry N w j.1 j.2) ∧ y.2 + forwardSaving N p ≤ forwardLimit σ N M p := by
  have hc := Discovery.Forward.price_le N p
  by_cases h : (eligible N p).card = 0
  · have hz : forwardSaving N p = 0 := by
      simp [forwardSaving,Discovery.Forward.empty_images h,h]
    simp only [forwardProfile_empty σ N M w old h,forwardLimit,ite_eq_left h,hz,add_zero]
    exact ⟨funext fun j => (Discovery.Forward.empty_entry h w j.1 j.2).symm,
      Nat.add_le_add_right (Nat.add_le_add_right hc _) _⟩
  let a := Discovery.Forward.load N p
  have hnz : a.1.peak.val ≠ 0 := mt (Discovery.Forward.empty_iff N p).mp h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hnz
  let d := Arena.narrow (width n) k
  have hd : d.val = k := Arena.narrow_ok _ _ ((Nat.lt_succ_self _).trans
    (hk.symm.trans_lt a.1.peak.isLt))
  have he : a.1.peak.val = d.val+1 := by rw [hd]; exact hk
  let t := Discovery.Forward.resize (program p) d a.1
  obtain ⟨ht,hf,hl⟩ := Discovery.Forward.resize_spec N p d he
  obtain ⟨ha,_,hz,hmeter⟩ := Discovery.Forward.loaded N p
  have hb : t.1.fee + forwardSaving N p =
      Discovery.Packed.packCost n (stackWidth n p) (eligible N p).card (imageCount N p) :=
    (congrArg (· + forwardSaving N p) hz).trans (Discovery.Forward.packing_gap n p _ _)
  have hs : a.2 + (width n+1) + t.2 ≤ forwardSetup N p (imageCount N p) :=
    Nat.add_le_add (Nat.add_le_add_right (hmeter.trans_le hc) _)
      (hf.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _))
  have hr := retreat_succ a.1.peak k hk
  change retreat (Discovery.Forward.load N p).1.peak = _ at hr
  simp only [forwardProfile,finishForward,finishSized,hr,forwardLimit,ite_eq_right h]
  exact runTable_from σ o N hn M w hm hw old (Discovery.Forward.covers N p)
    t.1 ha ht hb hs

end DyadicRank.Sieve.Pinned
