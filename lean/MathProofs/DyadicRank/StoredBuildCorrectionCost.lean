import MathProofs.DyadicRank.StoredBuildShort

/-! At arity three through eleven, every actual collision
removes enough independent rows for the fast rank bound. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Route (Input)
open MomentLocal (quota quota_base)
open StoredCut (grow multiplier)
open Radix.PrimeTape (Entry)
open StoredJet (Site)
variable {n p r : ℕ} {N : Input n}

theorem short_tree (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (b : ℕ) (q : Entry)
    (zs : List (Row n (Site n p))) (hl : 5*zs.length + p/2 ≤ 5*p)
    (hz : ∀ z ∈ zs, BoundedRow (grow p 2) z) :
    letI : Fact q.val.Prime := ⟨q.property⟩
    let A := compileCuts q.val b N (prepare N).1 (depth o) o.vertices 0 (fun _ => []) zs
    A.Simple ∧ A.cost ≤ 4*(quota n (Arena.entries N) r p * leafRate (depth o) p b) := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨hs,hc⟩ := tree_spec q.val b N zs (le_refl zs.length) hz (depth o) o.vertices
    0 0 (fun _ => []) le_rfl (fun _ _ _ h => (List.not_mem_nil h).elim)
  simp only [compileCuts_eq]
  exact ⟨hs,hc.trans (Nat.mul_le_mul_left 4 (short_spend o hr hp ha hl))⟩

theorem correction_spec (o : Order (Fin n)) (hr : 1 ≤ r) (hp : 3 ≤ p) (ht : p ≤ 11)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (b : ℕ) (q : Entry) :
    (correction o N p b q).Simple ∧ (correction o N p b q).cost ≤
      quota n (Arena.entries N) r p * coefficient (depth o) p b := by
  let Q := quota n (Arena.entries N) r p
  have hu : 1 ≤ Q := (Nat.succ_pos n).trans_le (quota_base n _ hr hp).1
  have hv : 0 < leafRate (depth o) p b := by
    unfold leafRate StoredCut.stretch
    positivity
  unfold correction
  have he := sieve_bound (L := 4*(Q*leafRate (depth o) p b))
    (n := n) (p := p) (fun zs => if zs.length < p then
      letI : Fact q.val.Prime := ⟨q.property⟩
      compileCuts q.val b N (prepare N).1 (depth o) o.vertices 0 (fun _ => []) zs
    else Block.zero) (by
      intro zs _ hz
      split
      · exact short_tree o hr hp ha b q zs (by omega) hz
      · exact ⟨True.intro,Nat.mul_pos (by decide) (Nat.mul_pos hu hv)⟩)
  refine ⟨he.1,he.2.trans ((Nat.mul_le_mul_right (multiplier p)
    (Nat.add_le_add_left hu (4*(Q*leafRate (depth o) p b)))).trans_eq ?_)⟩
  unfold Q coefficient
  ring

end DyadicRank.StoredBuild
