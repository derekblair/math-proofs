import MathProofs.HasseJump.BagCutoffCost

/-! # Costs of the two joint outputs

Unconditional exact search adds an exponential in the vertex count.
The adaptive output retains the width dependence of automatic recovery.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Transfer.Traversal

variable (M : CostModel)

theorem optimal_time :
    ∃ time, M.Runs optimal time ∧ PolyIn time (fun P =>
      Q (universeIndex (treewidth (HasseAdj P.code.rel))) + (3^P.code.N + P.code.N)) := by
  obtain ⟨u,C,e,left,hu⟩ := jumpResult_time M
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨z,right,hz⟩ := minimum_time M
  let R := fun P : Poset => Q (universeIndex (treewidth (HasseAdj P.code.rel)))
  let s := fun P : Poset => R P + (3^P.code.N + P.code.N)
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun P => P.code.N) s := self.mono fun P =>
    (Nat.le_add_left P.code.N (3^P.code.N)).trans (Nat.le_add_left _ (R P))
  have r : PolyIn R s := self.mono fun _ => Nat.le_add_right _ _
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have product := (r.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^e) id :=
    ⟨C,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have l : PolyIn u s := (PolyIn.comp
    (f := fun P => (R P + 1)*(P.code.N+1)) power product).mono hu
  have g : PolyIn v s := by
    refine PolyIn.comp (f := fun P : Poset => P) hv (((r.add r).add order).mono fun P => ?_)
    exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _
  have b : PolyIn z s := PolyIn.comp (f := fun P : Poset => P) hz
    (self.mono fun _ => Nat.le_add_left _ _)
  exact ⟨_,M.pair left (M.pair search right),l.add (g.add b)⟩

theorem adaptive_time :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs adaptive time ∧
      ∀ P, time P ≤ C * ((Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1) *
        (P.code.N + 1))^E := by
  obtain ⟨u,A,i,left,hu⟩ := jumpResult_time M
  obtain ⟨v,B,j,right,hv⟩ := product_time
    (accepted_poly (improve_time M) (P := fun P : Poset => P)
      (W := fun _ => []) (D := fun P => P.code.N) PTS.ident (PTS.const []) polyIn_csize_posets)
  refine ⟨fun P => u P + v P,A+B,i+j,M.pair left right,fun P => ?_⟩
  let b := (Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1) * (P.code.N + 1)
  have pos : 0 < b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  change u P + v P ≤ (A+B)*b^(i+j)
  rw [add_mul]
  exact Nat.add_le_add
    ((hu P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_right i j))))
    ((hv P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_left j i))))

theorem adaptive_bound :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs adaptive time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E := by
  obtain ⟨time,C,E,run,bound⟩ := adaptive_time M
  exact ⟨time,C,E,run,fun P => (bound P).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (width_factor _)) _))⟩

theorem fpt_adaptive : FPTComputable M jumpProblem adaptive := by
  obtain ⟨time,C,E,run,bound⟩ := adaptive_time M
  refine ⟨time,run,fun t => C * (Q (universeIndex t) + 1)^E,E,fun P => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound P

end HasseJump.Frontier.Exact
