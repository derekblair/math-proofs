import MathProofs.HasseJump.BagActiveFPT

/-! # Removing isolates still leaves an obstruction at width at most one -/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param Finset
open Transfer.Traversal (jumpProblem)

theorem lift_length (P : Poset) :
    (vertices (liftPoset P).val).length = 2 * P.code.N := by
  have privatePair (i : Fin P.code.N) :
      Covers (liftCode P.code).rel (copyE P.code (i,false)) (copyE P.code (i,true)) := by
    refine ⟨(liftCode_relabel P.code (i,false) (i,true)).mp ⟨rfl,rfl,.inl rfl⟩,?_⟩
    intro z h g
    have a := ((rel_liftCode P.code _ _).mp h).2.1
    have b := ((rel_liftCode P.code _ _).mp g).1
    exact Bool.noConfusion (a.symm.trans b)
  have all : support (liftPoset P).val = univ := by
    apply eq_univ_of_forall
    intro y
    apply (in_support (liftPoset P).val y).mpr
    obtain ⟨⟨i,b⟩,rfl⟩ := (copyE P.code).surjective y
    cases b
    · exact ⟨_,Or.inl (privatePair i)⟩
    · exact ⟨_,Or.inr (privatePair i)⟩
  rw [vertices_length,all,card_univ,Fintype.card_fin] <;> rfl

noncomputable def matching (n : ℕ) := (liftPoset (Power.discrete n)).val

theorem matching_width (n : ℕ) : treewidth (HasseAdj (matching n).code.rel) ≤ 1 := by
  have le := tw_liftCode (Power.discrete n).code
  rw [Power.discrete_width] at le
  exact le

theorem matching_length (n : ℕ) : (reducedTable (matching n)).length = 3^(2*n) := by
  rw [reduced_length,matching,lift_length] <;> rfl

/-- On this family every vertex is retained. Apply the full table
obstruction to these inputs alone, allowing arbitrary cell contents. -/
theorem no_matching_writer {f : Poset → Bank} (wide : ∀ n, 3^(2*n) ≤ (f (matching n)).length) :
    ¬ FPTComputable treeModel jumpProblem f := by
  rintro ⟨τ,run,h,e,time⟩
  let A := fun P : Poset => ∃ n, P = matching n
  have cost : Power.FPTOn treeModel A f := ⟨τ,run,h,e,fun P _ => time P⟩
  have cells : ∀ P, A P → 3^P.code.N ≤ (f P).length := by
    rintro _ ⟨n,rfl⟩
    exact wide n
  obtain ⟨N,cap⟩ := Power.bounded_of_gates (Power.gates_of_slices
    (Power.slices_of_fpt cost) cells)
  let n := N 0 + N 1 + 1
  have le := cap (matching n) ⟨n,rfl⟩
  let w := treewidth (HasseAdj (matching n).code.rel)
  change 2*n ≤ N w at le
  have small : w ≤ 1 := matching_width n
  rcases (show w = 0 ∨ w = 1 by omega) with eq | eq <;> rw [eq] at le <;> unfold n at le <;> omega

theorem no_fpt_reduced : ¬ FPTComputable treeModel jumpProblem reducedTable :=
  no_matching_writer (f := reducedTable) fun n => (matching_length n).ge

end HasseJump.Frontier.Exact.Active
