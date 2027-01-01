import MathProofs.DyadicRank.JointSolver
import MathProofs.DyadicRank.ProfileSupport

/-! Joint signed injection profiles. The selected coordinates may be
any finite set. Each field query is still a separate blocked injection
sieve, but the host opening and the modulus product are common. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Hier Sieve Finset
open Sieve.Pinned (Rows Role pin)
variable {n p r M : ℕ}

abbrev Coordinate (n p : ℕ) := Role p × Fin n

def pinQueries (o : Order (Fin n)) (M α : ℕ) (w : Rows n p) (live : Finset (Coordinate n p)) :
    ↥live → StoreQuery o :=
  fun i => rowQuery o M α (pin w i.val.1 i.val.2)

def pinValues (N : Input n) (w : Rows n p) (live : Finset (Coordinate n p)) : ↥live → ℤ :=
  fun i => Pinned.entry N w i.val.1 i.val.2

theorem pinAnswers (α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x) (w : Rows n p) (hm : 1 ≤ M)
    (hw : ∀ j, small M (w j)) (live : Finset (Coordinate n p)) :
    (∀ i, |pinValues N w live i| ≤ (WordSieve.bound n M p : ℤ)) ∧
    Answers o N r (WordSieve.bits n M p) (pinQueries o M α w live) (pinValues N w live)
      (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α r p) := by
  have eq (i : ↥live) : pinValues N w live i = Pinned.total N (pin w i.val.1 i.val.2) :=
    (Pinned.pin_eq o N hn w hm hw i.val.1 i.val.2).symm
  constructor
  · intro i
    have h := Pinned.small_pin hw i.val.1 i.val.2
    have hb := WordSieve.radius o N hn M _ _ _ hm (h (.inl false)) (h (.inl true))
      (fun j : Fin p => h (.inr j))
    rw [Fintype.card_fin] at hb
    rw [eq i]
    exact hb
  · intro i q hq hb t ht he
    let : Fact q.Prime := ⟨hq⟩
    have h := Pinned.small_pin hw i.val.1 i.val.2
    rw [eq i]
    exact MomentGrid.injectAt_spec (o := o) _ M α hb t ht hp he _ _ _
      (h (.inl false)) (h (.inl true)) (fun j : Fin p => h (.inr j))

def runPins (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r)
    (M : ℕ) (w : Rows n p) (live : Finset (Coordinate n p)) (old : BankWord n M p) :=
  jointSolve σ A α o N hr hp M p (pinQueries o M α w live) old

theorem runPins_spec (σ : PrimeTable.Screening) (A α : ℕ) (o : Order (Fin n)) (N : Input n)
    (hr : bounded (host N) r (depth o) o.vertices) (hp : 1 ≤ r) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (live : Finset (Coordinate n p)) (old : BankWord n M p) :
    let y := runPins σ A α o N hr hp M w live old
    y.1 = pinValues N w live ∧
      y.2 ≤ jointBudget σ A α o N r M p
        (MomentGrid.injectBound n (depth o) (WordSieve.bits n M p) M α r p) live.card := by
  obtain ⟨hz,hu⟩ := pinAnswers α o N hp hn w hm hw live
  have he := jointSolve_spec σ A α o N hr hp M p _ _ _ hz hu old
  rw [Fintype.card_coe] at he
  exact he

/-- Use the measured carry as the filter. The abstract set of nonzero
weights is needed only in the specification. -/
def activePins (M : ℕ) (w : Rows n p) :=
  univ.filter fun j : Coordinate n p => (probeWeight M (w j.1 j.2)).1 = true

theorem activePins_iff {w : Rows n p} (hw : ∀ j, small M (w j)) (j : Coordinate n p) :
    j ∈ activePins M w ↔ w j.1 j.2 ≠ 0 := by
  simp only [activePins,mem_filter,mem_univ,true_and,probeWeight_eq (hw j.1 j.2),decide_eq_true_eq]

theorem activePins_card {w : Rows n p} (hw : ∀ j, small M (w j)) :
    (activePins M w).card = supportSize w := by
  unfold supportSize
  apply congrArg Finset.card
  ext j
  simp only [activePins_iff hw,mem_filter,mem_univ,true_and]

def restorePins (live : Finset (Coordinate n p)) (x : ↥live → ℤ) (j : Coordinate n p) :=
  if h : j ∈ live then x ⟨j,h⟩ else 0

theorem restorePins_eq (N : Input n) (w : Rows n p) (hw : ∀ j, small M (w j)) :
    let live := activePins M w
    restorePins live (pinValues N w live) = fun j => Pinned.entry N w j.1 j.2 := by
  intro live
  funext j
  unfold restorePins
  split
  · rfl
  · rename_i h
    have hz : w j.1 j.2 = 0 := by
      by_contra he
      exact h ((activePins_iff hw j).mpr he)
    exact (Pinned.entry_zero N w j.1 j.2 hz).symm

end DyadicRank.Cache.Slots.Deferred.Direct
