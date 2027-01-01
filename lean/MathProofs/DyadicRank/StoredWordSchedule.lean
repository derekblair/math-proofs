import MathProofs.DyadicRank.StoredWordRounds
import MathProofs.DyadicRank.StoredNetSchedule

/-! The arithmetic is measured. One can still reserve u per
logical pivot unit for nonarithmetic work such as support access. -/
noncomputable section
namespace DyadicRank.StoredWord
open StoredFast (oddBits)
open MomentLocal (quota)
open Route (Input)
variable {n p r : ℕ} {N : Input n}

def front (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p u v : ℕ) :=
  StoredNet.front σ B o N p u v + (columns σ B o N p).sum

theorem front_le (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p u v : ℕ) :
    front σ B o N p u v ≤ StoredNet.front σ B o N p (u+rate (oddBits 2 B)) v := by
  unfold front
  refine (Nat.add_le_add_left (columns_le σ B o N p) _).trans_eq ?_
  unfold StoredNet.front
  ring

def bill (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p u v w : ℕ) :=
  let x := if hn : 0 < n then
    front σ B (StoredPad.order o) (StoredPad.hostList N ⟨0,hn⟩) p u v else 0
  x + (rounds σ B o N p w).sum

theorem bill_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (u v w : ℕ) :
    bill σ B o N p u v w ≤ StoredNet.reserve n (Arena.entries N) (depth o) p
      (quota n (Arena.entries N) r p) B (u+rate (oddBits 2 B)) v w := by
  refine le_trans ?_ (StoredNet.bill_bound σ B o hn hr hp ha _ v w)
  dsimp only [bill,StoredNet.bill]
  rw [rounds_eq]
  refine Nat.add_le_add_right ?_ _
  by_cases h : 0 < n
  · rw [dite_eq_left h,dite_eq_left h]
    exact front_le σ B _ _ p u v
  · simp only [dite_eq_right h,le_refl]

end DyadicRank.StoredWord
