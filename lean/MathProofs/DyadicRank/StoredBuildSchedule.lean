import MathProofs.DyadicRank.StoredBuildVisitRounds
import MathProofs.DyadicRank.StoredBuildDelivery

/-! A shared scatter, one pivot schedule per residue, full
inspection reserves and actual emitted lengths. These are logical
units, excluding indexing, storage and the generator's control. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Radix
open MomentLocal (quota)
open StoredFast (oddBits)
variable {n p r L : ℕ} {N : Route.Input n}

def Admitted (o : Order (Fin n)) (N : Route.Input n) (p b L : ℕ) :=
  ∀ q : PrimeTape.Entry, q.val ≤ 2^b → StoredPhysical.Valid N L q.val (cached o N p b q)

def bill (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Route.Input n)
    (p u v w : ℕ) :=
  (prepare N).2 + (StoredPivot.rounds σ B o N).sum*u +
    rescan p (inspections σ B o N p)*v + (emissions σ B (cached o N p (oddBits 2 B))).sum*w

def reserve (n e d p r B L u v w : ℕ) :=
  2*MomentTwin.transposePrice n e (Batch.bits n) +
    quota n e r p*(requests B*(StoredPivot.rate d*u+p.factorial*visitRate d p*v)) +
    requests B*L*w

theorem bill_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hl : Admitted o N p (oddBits 2 B) L) (u v w : ℕ) :
    bill σ B o N p u v w ≤ reserve n (Arena.entries N) (depth o) p r B L u v w := by
  have h : ∀ x ∈ emissions σ B (cached o N p (oddBits 2 B)), x ≤ L := by
    intro x hx
    unfold emissions at hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact (hl ⟨q.val,certified σ 2 B StoredFast.odd_pos q.val q.property⟩
      (StoredFast.odd_fit σ 2 B q.val q.property)).2.2.1
  have he := List.sum_le_length_nsmul _ _ h
  rw [emissions,List.length_map,List.length_attach,PrimeTape.Shift.supplied σ 2 B StoredFast.odd_pos,
    smul_eq_mul] at he
  have hu := Nat.mul_le_mul_right u (StoredPivot.rounds_bound σ B o N hr hp ha)
  have hv := Nat.mul_le_mul_right v (inspections_bound σ B o N hr hp ha)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (prepare_bound N) hu) hv)
    (Nat.mul_le_mul_right w he)).trans_eq ?_
  unfold reserve
  ring

end DyadicRank.StoredBuild
