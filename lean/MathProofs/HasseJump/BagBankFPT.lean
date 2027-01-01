import MathProofs.HasseJump.BagBankTime

/-! # Fixed-parameter cost of the complete ternary table

Allowing an arbitrary coefficient in the width relaxes the single
exponent criterion. Even a separate polynomial-time writer at each
fixed width forces a bound on the order size at that width. Conversely
one total machine suffices on every family with such a bound.
-/

namespace HasseJump.Frontier.Exact.Power
open HasseTreedepth Param
open Transfer.Traversal (jumpProblem)

/-- One program on all orders, with a time guarantee on the family. -/
def FPTOn (M : CostModel) (A : Poset → Prop) (f : Poset → Bank) : Prop :=
  ∃ τ, M.Runs f τ ∧ ∃ (h : ℕ → ℕ) (e : ℕ), ∀ P, A P →
    τ P ≤ h (treewidth (HasseAdj P.code.rel)) * (P.code.N+1)^e

/-- At fixed width the scale is the vertex count plus a constant.
Both the program and the polynomial may vary with the width. -/
def SlicePoly (M : CostModel) (A : Poset → Prop) (f : Poset → Bank) : Prop :=
  ∀ w, Affordable M (fun P => A P ∧ treewidth (HasseAdj P.code.rel) = w) f

def BoundedSlices (A : Poset → Prop) : Prop :=
  ∃ N : ℕ → ℕ, ∀ P, A P → P.code.N ≤ N (treewidth (HasseAdj P.code.rel))

/-- The exponent is a width-dependent witness in the analysis. The
machine receives only the order and never needs to evaluate this function. -/
def WidthGates (A : Poset → Prop) : Prop :=
  ∃ d : ℕ → ℕ, ∀ P, A P → active (d (treewidth (HasseAdj P.code.rel))) P = true

variable {M : CostModel} {A : Poset → Prop} {f : Poset → Bank}

theorem slices_of_fpt (cost : FPTOn M A f) : SlicePoly M A f := by
  obtain ⟨τ,run,h,e,time⟩ := cost
  intro w
  refine ⟨τ,run,h w,e,fun x => ?_⟩
  have le := time x.val x.property.1
  rw [x.property.2] at le
  have n : x.val.code.N ≤ scale x := Nat.le_add_left _ _
  exact le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ n) e))

theorem gates_of_slices (cost : SlicePoly treeModel A f)
    (wide : ∀ P, A P → 3^P.code.N ≤ (f P).length) : WidthGates A := by
  have each : ∀ w : ℕ, ∃ d, ∀ P, A P ∧ treewidth (HasseAdj P.code.rel) = w →
      region d P := by
    intro w
    exact region_of_affordable (cost w) (fun P h => wide P h.1)
  choose d hd using each
  exact ⟨d,fun P hp => (region_exact _ P (hd _ P ⟨hp,rfl⟩)).1⟩

theorem bounded_of_gates (gates : WidthGates A) : BoundedSlices A := by
  obtain ⟨d,test⟩ := gates
  refine ⟨fun w => (w+2)^(73*d w*(w+1)),fun P hp => ?_⟩
  have le : P.code.N ≤ 3^P.code.N :=
    (show P.code.N < 2^P.code.N from Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  exact le.trans (active_region _ P (test P hp))

theorem fpt_of_bounded (M : CostModel) (bounded : BoundedSlices A) :
    FPTOn M A finalTable := by
  obtain ⟨N,cap⟩ := bounded
  obtain ⟨τ,run,C,e,time⟩ := final_time M
  obtain ⟨D,j,input⟩ := polyIn_csize_posets
  refine ⟨τ,run,fun w => C * (3^(N w) + D * (N w+1)^j + 1)^e,0,fun P hp => ?_⟩
  rw [pow_zero,mul_one]
  have n := cap P hp
  have size : csize P ≤ D * (N (treewidth (HasseAdj P.code.rel))+1)^j :=
    (input P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ n) j))
  have power := Nat.pow_le_pow_right (by decide : 0 < 3) n
  exact (time P).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.add_le_add power size)) e))

theorem fpt_iff_bounded (A : Poset → Prop) :
    FPTOn treeModel A finalTable ↔ BoundedSlices A :=
  ⟨fun cost => bounded_of_gates (gates_of_slices (slices_of_fpt cost)
    (fun P _ => (final_length P).ge)),fpt_of_bounded treeModel⟩

theorem fpt_iff_gates (A : Poset → Prop) :
    FPTOn treeModel A finalTable ↔ WidthGates A :=
  ⟨fun cost => gates_of_slices (slices_of_fpt cost) (fun P _ => (final_length P).ge),
    fun gates => fpt_of_bounded treeModel (bounded_of_gates gates)⟩

theorem fpt_iff_slices (A : Poset → Prop) :
    FPTOn treeModel A finalTable ↔ SlicePoly treeModel A finalTable :=
  ⟨slices_of_fpt,fun cost =>
    (fpt_iff_gates A).mpr (gates_of_slices cost (fun P _ => (final_length P).ge))⟩

def discrete (n : ℕ) : Poset where
  code := ⟨n,fun _ _ => false⟩
  isPoset := by
    change IsStrictOrder (Fin n) (fun _ _ => false = true)
    exact { irrefl := fun _ h => Bool.noConfusion (show false = true from h)
            trans := fun _ _ _ h _ => Bool.noConfusion (show false = true from h) }

theorem discrete_width (n : ℕ) : treewidth (HasseAdj (discrete n).code.rel) = 0 := by
  have td : TreedepthLE (HasseAdj (discrete n).code.rel) 1 := by
    refine ⟨⟨fun _ => none,fun _ => 1,fun _ _ => rfl,?_,fun _ => le_rfl,?_⟩⟩
    · intro x y h
      cases h
    · rintro x y (h|h) <;> exact Bool.noConfusion (show false = true from h.1)
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le
    (s := {t | TreewidthLE (HasseAdj (discrete n).code.rel) t}) (treewidthLE_of_treedepth td))

/-- Matching the output length on antichains alone already rules out
an FPT writer. No restriction is placed on the contents of its cells. -/
theorem no_fpt_writer (wide : ∀ n, 3^n ≤ (f (discrete n)).length) :
    ¬ FPTComputable treeModel jumpProblem f := by
  rintro ⟨τ,run,h,e,time⟩
  let D := fun P : Poset => ∃ n, P = discrete n
  have cost : FPTOn treeModel D f := ⟨τ,run,h,e,fun P _ => time P⟩
  have cells : ∀ P, D P → 3^P.code.N ≤ (f P).length := by
    rintro _ ⟨n,rfl⟩
    exact wide n
  obtain ⟨N,cap⟩ := bounded_of_gates (gates_of_slices (slices_of_fpt cost) cells)
  have bad := cap (discrete (N 0+1)) ⟨N 0+1,rfl⟩
  rw [discrete_width] at bad
  exact Nat.not_succ_le_self (N 0) bad

theorem no_fpt_final : ¬ FPTComputable treeModel jumpProblem finalTable :=
  no_fpt_writer (f := finalTable) (fun n => (final_length (discrete n)).ge)

end HasseJump.Frontier.Exact.Power
