import MathProofs.DyadicRank.FlatSupplyZero
import MathProofs.DyadicRank.FlatSupplyRate

/-! The returned test count includes all capacity comparisons.
For the combined charge, setup pays only the sentinel. The other
comparisons are included once in the cumulative block bill. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A k m c : ℕ} {b : Memory A}

theorem Ready.obtain_spec (h : Ready b) (hs : stop k m c < 2^A) :
    let r := obtainBank b k m c
    r.1.1 = some (narrow A (stop k m c)) ∧
      ∃ t, r.2 = reserveFee A k m c+t ∧ Reached b (stop k m c) r.1.2 t := by
  have hr : reserve A k m c = (some (narrow A (stop k m c)),reserveFee A k m c) := by
    unfold stop base at hs ⊢
    rw [reserve_eq,ite_eq_left hs]
  have he := h.reach_spec (narrow A (stop k m c)) (A+1) (by omega)
  rw [narrow_ok _ _ hs] at he
  simp only [obtainBank,hr]
  exact ⟨trivial,_,rfl,he⟩

def setup (A k m c : ℕ) := reserveFee A k m c + (A+1)

theorem supply (hs : stop k m c < 2^A) :
    let r := obtainBank (empty A) k m c
    let u := r.1.2
    r.1.1 = some (narrow A (stop k m c)) ∧ Sized u (stop k m c) ∧
      Image k (boot m c).1 u.data ∧
      r.2 = reserveFee A k m c+(cursorWidth (stop k m c)+1)*(A+1) ∧
      setup A k m c + bill u ≤ setup A k m c + (20*A+22)*stop k m c := by
  obtain ⟨hr,t,ht,g⟩ := (empty_sized A).toReady.obtain_spec hs
  obtain ⟨hu,hi⟩ := from_empty g
  have he := g.control
  rw [hu.totals.2.1] at he
  change t+0*(A+1) = _ at he
  rw [Nat.zero_mul,Nat.add_zero] at he
  exact ⟨hr,hu,hi,ht.trans (congrArg (reserveFee A k m c + ·) he),
    Nat.add_le_add_left hu.bill_le _⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
