import MathProofs.HasseJump.BagAtomScan

/-! # The complete jump and width report at the true cutoff -/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Transfer.Traversal

def automaticJoint (P : Poset) := joint P (scan P)

theorem automaticJoint_spec (P : Poset) :
    let s := automaticJoint P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 :=
  joint_spec P (scan P) (scan_eq P).ge

theorem width_budget (P : Poset) :
    Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1 ≤ demand P ^ 73 := by
  let w := treewidth (HasseAdj P.code.rel)
  change Q (universeIndex w) + 1 ≤ ((population P + 2)^(w+1))^73
  rw [← pow_mul,Nat.mul_comm (w+1)]
  exact (width_factor w).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (width_population P) 2) _)

private theorem size_bounds :
    PolyIn (fun P : Poset => P.code.N) scale ∧
    PolyIn (fun P : Poset => Q (universeIndex (treewidth (HasseAdj P.code.rel)))) scale := by
  have d : PolyIn demand scale := PolyIn.self.mono fun _ => Nat.le_add_right _ _
  exact ⟨PolyIn.self.mono (fun _ => Nat.le_add_left _ _),
    (District.power_poly d 73).mono (fun P => (Nat.le_succ _).trans (width_budget P))⟩

private theorem guess_bound (M : CostModel) :
    ∃ v, M.Runs (fun P : Poset => guess P.code) v ∧ PolyIn v scale := by
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨n,r⟩ := size_bounds
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  refine ⟨v,search,PolyIn.comp (f := fun P : Poset => P) hv
    (((r.add r).add order).mono fun P : Poset => ?_)⟩
  exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _

theorem automaticJoint_time (M : CostModel) :
    ∃ time, M.Runs automaticJoint time ∧ PolyIn time scale := by
  obtain ⟨u,C,e,left,hu⟩ := jumpResult_time M
  obtain ⟨v,search,g⟩ := guess_bound M
  obtain ⟨z,right,hz⟩ := with_scan (cutoff_time M)
  obtain ⟨n,r⟩ := size_bounds
  have product := (r.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^e) id :=
    ⟨C,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have l : PolyIn u scale := (PolyIn.comp (f := fun P : Poset =>
    (Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1)*(P.code.N+1)) power product).mono hu
  exact ⟨_,M.pair left (M.pair search right),l.add (g.add hz)⟩

theorem atom_time (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs automaticJoint time ∧
      ∀ P, time P ≤ C * ((population P+2)^(73*(treewidth (HasseAdj P.code.rel)+1)) *
        (P.code.N+1))^E := by
  obtain ⟨time,run,C,E,bound⟩ := automaticJoint_time M
  refine ⟨time,C,E,run,fun P => ?_⟩
  let a := population P
  let w := treewidth (HasseAdj P.code.rel)
  let u := (a+2)^(73*(w+1))
  have cap : demand P < u :=
    Nat.pow_lt_pow_right (by omega : 1 < a+2) (by omega : w+1 < 73*(w+1))
  have pos : 1 ≤ u := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine (bound P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ E))
  change demand P + P.code.N + 1 ≤ u * (P.code.N+1)
  have extra : P.code.N ≤ u * P.code.N := Nat.le_mul_of_pos_left _ pos
  rw [Nat.mul_succ]
  omega

noncomputable def atomProblem : Parameterized where
  I := Poset
  size P := P.code.N
  param := population

theorem fpt_atom (M : CostModel) : FPTComputable M atomProblem automaticJoint := by
  obtain ⟨time,C,E,run,bound⟩ := atom_time M
  refine ⟨time,run,fun q => C * ((q+2)^(73*(q+1)))^E,E,fun P => ?_⟩
  change time P ≤ C * ((population P+2)^(73*(population P+1)))^E * (P.code.N+1)^E
  rw [Nat.mul_assoc,← mul_pow]
  refine (bound P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _))
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (width_population P)))

end HasseJump.Frontier.Exact.Atoms
