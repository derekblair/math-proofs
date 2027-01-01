import MathProofs.HasseJump.BagBlocksFPT
import MathProofs.HasseJump.BagActiveMatching

/-! # An unbounded family admitted by the component table

The previous table has exponentially many cells on matchings. Here
every group lies within a single private pair of the lift.
-/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param Finset
open Active (matching)

theorem matching_largest (n : ℕ) : largest (matching n) ≤ 2 := by
  let p := (Power.discrete n).code
  let f := (copyE p).symm
  have same (a b : Fin (2*p.N)) (e : (liftCode p).rel a b) : (f a).1 = (f b).1 := by
    rcases ((rel_liftCode p a b).mp e).2.2 with eq | cov
    · exact eq
    exact Bool.noConfusion (show false = true from cov.1)
  apply (largest_le_iff (matching n) 2).mpr
  intro i
  rcases (group (matching n) i).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · simp [empty]
  let R := (group (matching n) i).filter fun y => (f y).1 = (f x).1
  have heq : group (matching n) i = R := by
    refine closed_eq (matching n) (filter_subset _ _) ?_ ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
    intro a ha b edge
    obtain ⟨m,eq⟩ := mem_filter.mp ha
    have e : (f a).1 = (f b).1 :=
      edge.elim (fun h => same a b h.1) (fun h => (same b a h.1).symm)
    rw [mem_group,label_edge (matching n) edge] at m
    exact mem_filter.mpr ⟨(mem_group _ _ _).mpr m,e.symm.trans eq⟩
  have sub : R ⊆ {copyE p ((f x).1,false),copyE p ((f x).1,true)} := by
    intro a ha
    have eq := (mem_filter.mp ha).2
    rw [mem_insert,mem_singleton]
    have back : copyE p ((f x).1,(f a).2) = a := by
      rw [← eq]
      exact (copyE p).apply_symm_apply a
    cases h : (f a).2
    · rw [h] at back
      exact .inl back.symm
    · rw [h] at back
      exact .inr back.symm
  rw [heq]
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

theorem matching_bound (n : ℕ) : (finalTable (matching n)).length ≤ 20*n+1 := by
  have cap := (final_bounds (matching n)).2
  have le := Nat.pow_le_pow_right (by decide : 0 < 3) (matching_largest n)
  have scale := Nat.mul_le_mul_left (2*n) le
  change (finalTable (matching n)).length ≤ 2*n * 3^largest (matching n) + (2*n+1) at cap
  change 2*n * 3^largest (matching n) ≤ 2*n * 9 at scale
  omega

theorem matching_small : smallTable (fun P => ∃ n, P = matching n) := by
  refine ⟨fun _ => 9,0,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [pow_zero,mul_one]
  exact Nat.pow_le_pow_right (by decide : 0 < 3) (matching_largest n)

theorem matching_writer (M : CostModel) :
    Power.FPTOn M (fun P => ∃ n, P = matching n) finalTable :=
  writer_of_small M matching_small

end HasseJump.Frontier.Exact.Blocks
