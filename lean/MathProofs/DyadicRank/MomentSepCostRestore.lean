import MathProofs.DyadicRank.MomentSepCostRows
import MathProofs.DyadicRank.MomentDensityParts

/-! A bound measured before restoring the separator. All
universal vertices together add at most one local label,
regardless of their number or their weights. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open Cache.Slots.Deferred.Direct (arcCount)
open MomentDensity (degree)
open MomentDuo (batchSize)
open MomentJoint (Universal)
open MomentTwin (Undirected)
open Route (Input)
open Sieve.Pinned (Rows)
variable {n p d : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Fin n → Bool} {b : Bool}

theorem restored_batch (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (x : Fin n) (hx : x ∉ S)
    (hr : f x = b → (MomentTrace.rows (erase N S) (erase N S x).toFinset univ).card ≤ d) :
    batchSize (side N S f b) x ≤ 3*(d+1)*degree (side N S f b) x := by
  let A := if f x = b then MomentTrace.rows (erase N S) (erase N S x).toFinset univ else ∅
  have ha : A.card ≤ d := by
    by_cases hf : f x = b
    · unfold A
      rw [ite_eq_left hf]
      exact hr hf
    · simp [A,hf]
  have he (y : Fin n) (hy : y ∈ erase N S x) (hf : f x = b) :
      (erase N S y).toFinset ∈ A := by
    unfold A
    rw [ite_eq_left hf]
    exact mem_image.mpr ⟨y,List.mem_toFinset.mpr hy,by rw [inter_univ]⟩
  exact augmented_batch (side_symm hu S f b) (side_loopless hn S f b)
    (row_pool hu hh hc hx he)
    ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ha)))

theorem restored_records (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hr : ∀ x ∉ S, f x = b → (MomentTrace.rows (erase N S) (erase N S x).toFinset univ).card ≤ d) :
    MomentFive.records (side N S f b) ≤
      3*(d+1)*arcCount (side N S f b) + penalty (side N S f b) S :=
  collect (side_symm hu S f b) (side_loopless hn S f b)
    (fun x hx => restored_batch hu hn hh hc x hx (hr x hx))

theorem restored_units (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hr : ∀ x ∉ S, f x = b → (MomentTrace.rows (erase N S) (erase N S x).toFinset univ).card ≤ d)
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (side N S f b) M w ≤
      n+1+Arena.entries N+(3*(d+1)*Arena.entries N+S.card*(3*n^2)) :=
  side_budget (restored_records hu hn hh hc hr) o M w

theorem parts_units (hu : Undirected N) (hn : ∀ x, x ∉ N x)
    (hh : ∀ x ∈ S, Universal N x) (hc : Closed N S f)
    (hp : MomentDensity.Parts (erase N S) f d)
    (o : Order (Fin n)) (M : ℕ) (w : Rows n p) :
    MomentFive.units o (side N S f false) M w ≤
      n+1+Arena.entries N+(3*(d+1)*Arena.entries N+S.card*(3*n^2)) :=
  restored_units hu hn hh hc
    (fun x _ => MomentDensity.part_rows ((closed_iff N S f).mp hc) hp x) o M w

end DyadicRank.MomentSep
