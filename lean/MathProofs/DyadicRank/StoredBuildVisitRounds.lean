import MathProofs.DyadicRank.StoredBuildVisits
import MathProofs.DyadicRank.StoredBuildDeliveryBudget
import MathProofs.DyadicRank.StoredFastBudget

/-! Repeat full-list scans even for short collision leaves.
The width can change with the evaluation field. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Radix
open MomentLocal (quota)
variable {n p r q : ℕ} [Fact q.Prime]

def visitRate (d p : ℕ) := 8*d*p*(d+2)

theorem visits_root (o : Order (Fin n)) (N : Route.Input n)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    visits q N (prepare N).1 p (depth o) o.vertices 0 ≤
      quota n (Arena.entries N) r p * visitRate (depth o) p := by
  have hd : 0+(depth o+1)*r+1 ≤ (depth o+2)*r := by rw [Nat.succ_mul (depth o+1)]; omega
  have hx := visits_bound (q := q) N (prepare N).1 p _ _ _ o.nodup ha hd
  rw [o.covers] at hx
  refine hx.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (width_le N))).trans ?_)
  calc
    _ = (n+2*Arena.entries N)*r*(4*depth o*p*(depth o+2)) := by ring
    _ ≤ 2*quota n (Arena.entries N) r p*(4*depth o*p*(depth o+2)) :=
      Nat.mul_le_mul_right _ (StoredFast.row_room n _ hr hp)
    _ = _ := by unfold visitRate; ring

def inspections (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Route.Input n) (p : ℕ) :=
  (σ.run 2 (requests B)).1.attach.map fun a : {x // x ∈ (σ.run 2 (requests B)).1} =>
    letI : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
    visits a.val N (prepare N).1 p (depth o) o.vertices 0

theorem inspections_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (N : Route.Input n) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) :
    rescan p (inspections σ B o N p) ≤
      quota n (Arena.entries N) r p * (requests B * (p.factorial * visitRate (depth o) p)) := by
  have h : ∀ x ∈ inspections σ B o N p,
      x ≤ quota n (Arena.entries N) r p * visitRate (depth o) p := by
    intro x hx
    unfold inspections at hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    let : Fact a.val.Prime := ⟨certified σ 2 B StoredFast.odd_pos a.val a.property⟩
    exact visits_root (q := a.val) o N hr hp ha
  rw [rescan_eq]
  refine (Nat.mul_le_mul_left _ (List.sum_le_length_nsmul _ _ h)).trans_eq ?_
  rw [inspections,List.length_map,List.length_attach,PrimeTape.Shift.supplied σ 2 B StoredFast.odd_pos,
    smul_eq_mul]
  ring

end DyadicRank.StoredBuild
