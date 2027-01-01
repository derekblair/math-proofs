import MathProofs.HasseJump.BagPairsRange

/-! # Unconditional exact search in the local vertex cover parameter

Charge the power (q+1)^(w+1) where q is the largest component
minimum vertex cover size. The exponent uses the true width w.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Transfer.Traversal
open Slices (ceiling)

def automaticJoint (P : Poset) := joint P (ceiling (guess P.code))

theorem automaticJoint_spec (P : Poset) :
    let s := automaticJoint P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 :=
  active_exact P

noncomputable def scale (P : Poset) :=
  let w := treewidth (HasseAdj P.code.rel)
  Q (universeIndex w) + demand P + P.code.N

private theorem size_bounds :
    PolyIn (fun P : Poset => P.code.N) scale ∧
    PolyIn (fun P : Poset => Q (universeIndex (treewidth (HasseAdj P.code.rel)))) scale ∧
    PolyIn demand scale := by
  have self : PolyIn scale scale := PolyIn.self
  refine ⟨self.mono ?_,self.mono ?_,self.mono ?_⟩
  · intro P
    exact Nat.le_add_left _ _
  · intro P
    exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · intro P
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

private theorem guess_bound (M : CostModel) :
    ∃ v, M.Runs (fun P : Poset => guess P.code) v ∧ PolyIn v scale := by
  obtain ⟨v,search,hv⟩ := guess_time M
  obtain ⟨n,r,_⟩ := size_bounds
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  refine ⟨v,search,PolyIn.comp (f := fun P : Poset => P) hv
    (((r.add r).add order).mono fun P : Poset => ?_)⟩
  exact Nat.add_le_add_right (Nat.add_le_add (guess_budget P).2.1 (guess_budget P).2.2) _

theorem with_guess {M : CostModel} {Y : Type} [Code Y] {f : Poset × ℕ → Y}
    (cost : ∃ t, M.Runs f t ∧ PolyIn t (fun q => (largest q.1 q.2+2)^(q.2+1) + csize q)) :
    ∃ t, M.Runs (fun P : Poset => f (P,ceiling (guess P.code))) t ∧ PolyIn t scale := by
  obtain ⟨z,right,hz⟩ := cost
  obtain ⟨v,search,g⟩ := guess_bound M
  obtain ⟨a,copy,ha⟩ := (PTS.ident (M := M) (α := Poset)).1
  have lim : PTS M ceiling := (PTS.const 5).mul (PTS.ident.add (PTS.const 1))
  obtain ⟨b,scaleRun,hb⟩ := lim.1
  obtain ⟨n,r,d⟩ := size_bounds
  let pack := fun P : Poset => (P,ceiling (guess P.code))
  have order := PolyIn.comp (f := fun P : Poset => P) polyIn_csize_posets n
  have init : PolyIn a scale := PolyIn.comp (f := fun P : Poset => P) ha order
  have t : PolyIn (fun P : Poset => csize (guess P.code)) scale :=
    (r.add (PolyIn.const 1)).mono fun P : Poset => by
      rw [csize_nat]
      exact Nat.succ_le_succ (guess_budget P).2.2
  have scaled := PolyIn.comp (f := fun P : Poset => guess P.code) hb t
  have limit := PolyIn.comp (f := fun P : Poset => guess P.code) lim.2 t
  have cells : PolyIn (fun P : Poset =>
      (largest P (ceiling (guess P.code))+2)^(ceiling (guess P.code)+1)) scale :=
    (r.mul (District.power_poly d 12)).mono fun P =>
      (power_bound P).trans (Nat.mul_le_mul_right _ (guess_budget P).1)
  have final : PolyIn (fun P : Poset => z (pack P)) scale := by
    refine PolyIn.comp (f := pack) hz
      ((cells.add ((order.add limit).add (PolyIn.const 1))).mono fun P : Poset => ?_)
    exact le_rfl
  exact ⟨_,M.comp (M.pair copy (M.comp search scaleRun)) right,(init.add (g.add scaled)).add final⟩

theorem automaticJoint_time (M : CostModel) :
    ∃ time, M.Runs automaticJoint time ∧ PolyIn time scale := by
  obtain ⟨u,C,e,left,hu⟩ := jumpResult_time M
  obtain ⟨v,search,g⟩ := guess_bound M
  obtain ⟨z,right,hz⟩ := with_guess (cutoff_time M)
  obtain ⟨n,r,_⟩ := size_bounds
  have product := (r.add (PolyIn.const 1)).mul (n.add (PolyIn.const 1))
  have power : PolyIn (fun i : ℕ => C * i^e) id :=
    ⟨C,e,fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ i) _)⟩
  have l : PolyIn u scale := (PolyIn.comp (f := fun P : Poset =>
    (Q (universeIndex (treewidth (HasseAdj P.code.rel))) + 1)*(P.code.N+1)) power product).mono hu
  exact ⟨_,M.pair left (M.pair search right),l.add (g.add hz)⟩

theorem cover_time (M : CostModel) :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs automaticJoint time ∧
      ∀ P, time P ≤ C * ((coverNumber P+2)^(73*(treewidth (HasseAdj P.code.rel)+1)) *
        (P.code.N+1))^E := by
  obtain ⟨time,run,C,E,bound⟩ := automaticJoint_time M
  refine ⟨time,C*2^E,E,run,fun P => ?_⟩
  let q := coverNumber P
  let w := treewidth (HasseAdj P.code.rel)
  let u := (q+2)^(73*(w+1))
  have hi : Q (universeIndex w)+1 ≤ u :=
    (width_factor w).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (width_le_cover P) 2) _)
  have cap : demand P ≤ u := (Nat.pow_le_pow_left (Nat.le_succ (q+1)) (w+1)).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have top : scale P+1 ≤ 2 * (u * (P.code.N+1)) := by
    have step : P.code.N ≤ u * P.code.N := Nat.le_mul_of_pos_left _ (by omega)
    change Q (universeIndex w) + demand P + P.code.N + 1 ≤ _
    rw [Nat.mul_succ]
    omega
  refine (bound P).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left top E)).trans ?_)
  rw [mul_pow]
  exact (Nat.mul_assoc C (2^E) _).ge

noncomputable def coverProblem : Parameterized where
  I := Poset
  size P := P.code.N
  param := coverNumber

theorem fpt_cover (M : CostModel) : FPTComputable M coverProblem automaticJoint := by
  obtain ⟨time,C,E,run,bound⟩ := cover_time M
  refine ⟨time,run,fun q => C * ((q+2)^(73*(q+1)))^E,E,fun P => ?_⟩
  change time P ≤ C * ((coverNumber P+2)^(73*(coverNumber P+1)))^E * (P.code.N+1)^E
  rw [Nat.mul_assoc,← mul_pow]
  refine (bound P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ ?_) _))
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (width_le_cover P)))

end HasseJump.Frontier.Exact.Pairs
