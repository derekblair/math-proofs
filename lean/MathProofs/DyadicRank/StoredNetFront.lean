import MathProofs.DyadicRank.StoredNetRounds

/-! One independent program per prime means one inspection
reserve per prime, regardless of the number of collision leaves. -/
noncomputable section
namespace DyadicRank.StoredNet
open Radix
open StoredBuild (prepare inspections visitRate)
open MomentLocal (quota)
open Route (Input)
variable {n p r : ℕ} {N : Input n}

theorem inspect_once (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Input n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    (inspections σ B o N p).sum ≤
      quota n (Arena.entries N) r p * (requests B * visitRate (depth o) p) := by
  have h : ∀ x ∈ inspections σ B o N p,
      x ≤ quota n (Arena.entries N) r p * visitRate (depth o) p := by
    intro x hx
    unfold inspections at hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    letI : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
    exact StoredBuild.visits_root (q := a.val) o N hr hp ha
  refine (List.sum_le_length_nsmul _ _ h).trans_eq ?_
  rw [inspections,List.length_map,List.length_attach,
    PrimeTape.Shift.supplied σ 2 B StoredFast.odd_pos,smul_eq_mul]
  ring

def front (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p u v : ℕ) :=
  (prepare N).2 + (StoredPivot.rounds σ B o N).sum*u + (inspections σ B o N p).sum*v

def setup (n e d p Q B u v : ℕ) :=
  2*MomentTwin.transposePrice n e (Batch.bits n) +
    Q*(requests B*(StoredPivot.rate d*u + visitRate d p*v))

theorem front_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (u v : ℕ) :
    front σ B o N p u v ≤
      setup n (Arena.entries N) (depth o) p (quota n (Arena.entries N) r p) B u v := by
  have hu := Nat.mul_le_mul_right u (StoredPivot.rounds_bound σ B o N hr hp ha)
  have hv := Nat.mul_le_mul_right v (inspect_once σ B o N hr hp ha)
  exact (Nat.add_le_add (Nat.add_le_add (StoredBuild.prepare_bound N) hu) hv).trans_eq
    (by unfold setup; ring)

end DyadicRank.StoredNet
