import MathProofs.DyadicRank.StoredBuildProgram
import MathProofs.DyadicRank.StoredPivotRounds
import MathProofs.DyadicRank.WordVisit

/-! Count emitted instructions on precisely the screened list. A
second schedule allows a complete pivot traversal at every leaf
of the collision recursion, with no sharing between leaves. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Radix
open StoredFast (oddBits odd_pos odd_fit)
open StoredJet (Family)
variable {n p ρ : ℕ} {N : Route.Input n}

def emissions (σ : PrimeTable.Screening) (B : ℕ) (P : Family n p) :=
  (σ.run 2 (requests B)).1.attach.map fun q =>
    (P ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩).code.length

theorem emissions_bound (σ : PrimeTable.Screening) (B : ℕ)
    (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ ρ) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) ρ (depth o) o.vertices) :
    (emissions σ B (family o N p ρ (oddBits 2 B))).sum ≤
      requests B * limit n (Arena.entries N) (depth o) p ρ (oddBits 2 B) := by
  have h : ∀ x ∈ emissions σ B (family o N p ρ (oddBits 2 B)),
      x ≤ limit n (Arena.entries N) (depth o) p ρ (oddBits 2 B) := by
    intro x hx
    unfold emissions at hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    let a : PrimeTape.Entry := ⟨q.val,certified σ 2 B odd_pos q.val q.property⟩
    exact (ready o hn hr hp ha a (odd_fit σ 2 B q.val q.property)).2.2.1
  refine (List.sum_le_length_nsmul _ _ h).trans_eq ?_
  rw [emissions,List.length_map,List.length_attach,PrimeTape.Shift.supplied σ 2 B odd_pos,
    smul_eq_mul]

def rescan (p : ℕ) (fees : List ℕ) :=
  WordSieve.leafSum p (fun _ => fees.sum)

theorem rescan_eq (p : ℕ) (fees : List ℕ) :
    rescan p fees = p.factorial * fees.sum := by
  unfold rescan
  induction p with
  | zero => simp [WordSieve.leafSum]
  | succ p ih =>
    rw [WordSieve.leafSum,ih,Nat.factorial_succ]
    ring

end DyadicRank.StoredBuild
