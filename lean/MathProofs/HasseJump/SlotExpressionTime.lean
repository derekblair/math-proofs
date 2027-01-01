import MathProofs.HasseJump.SlotRulesTime

/-! # Histogram, jump number and indexing from a supplied directed expression

The unconditioned computation uses the original palette. For all three
grid operations we charge the two extra colours inside the time bound.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param
open Extrema.Program (report prepare prepare_card bins pts_report report_correct)
open scoped Classical
noncomputable section

def evaluate (q : ℕ × Tape) := report (emitter (Shadows.normalize q))

theorem evaluate_time {M : CostModel} : Within M (charge allowance) evaluate :=
  (Within.pre (r := fun q : ℕ × Tape => allowance q.1) Shadows.pts_normalize emission_time
    (fun q => allowance q.1) (fun _ => rfl)).post pts_report

theorem evaluate_eq {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
    {t : Term V K} {E : V → V → Bool} (pres : t.Presents true (fun x y => E x y = true))
    (d : V → ℕ) (hd : ∀ x y, E x y = true → d x < d y)
    {k : ℕ} {c : K → ℕ} (inj : Function.Injective c) (lim : ∀ i, c i < k) :
    evaluate (k,anonymous c t) = report (prepare t) := by
  obtain ⟨same,fresh⟩ := clean_correct pres
  have size : (emitter (Shadows.normalize (k,anonymous c t))).1 = (prepare t).1 := by
    rw [Shadows.normalize_eq inj lim,prepare_card]
    exact (compiles same fresh d hd k c inj lim).1
  have words : bins (emitter (Shadows.normalize (k,anonymous c t))) = bins (prepare t) :=
    correct pres d hd k c inj lim
  simp only [evaluate,report,size,words]

theorem evaluate_covers {P : Poset} {k : ℕ} {t : Term (Fin P.code.N) (Fin k)}
    (pres : t.Presents true (Covers P.code.rel)) :
    let out := evaluate (k,anonymous Fin.val t)
    out.1.map Binary.value = (List.range (P.code.N+1)).map (fun j =>
      (Finset.univ.filter fun S => Feasible (coversB P.code.rel) S ∧ cardRel S = j).card) ∧
    out.2 = jumpNumber P := by
  have : IsStrictOrder _ P.code.rel := P.isPoset
  obtain ⟨d,hd⟩ := coversB_labelable (lt := P.code.rel)
  have h : t.Presents true (fun x y => coversB P.code.rel x y = true) :=
    ⟨pres.1,pres.2.1,fun x y => (pres.2.2 x y).trans (coversB_eq_true P.code.rel).symm⟩
  rw [evaluate_eq h d hd (k := k) (c := Fin.val) Fin.val_injective (fun i => i.isLt)]
  exact report_correct (P := P) pres

def byPalette {A : Type} [Code A] (k : A → ℕ) : Parameterized where
  I := A
  size := csize
  param := k

theorem fpt_of_charge {A B : Type} [Code A] [Code B] {M : CostModel}
    (k : A → ℕ) (g : ℕ → ℕ) {f : A → B}
    (h : Within M (fun a => csize a + g (k a)) f) :
    FPTComputable M (byPalette k) f := by
  obtain ⟨t,run,c,e,bound⟩ := h.1
  refine ⟨t,run,fun r => c * (g r + 1)^e,e,fun a => (bound a).trans ?_⟩
  change c * (csize a + g (k a) + 1)^e ≤ c * (g (k a) + 1)^e * (csize a + 1)^e
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

theorem expression_fpt (M : CostModel) :
    FPTComputable M (byPalette fun q : ℕ × Tape => q.1) evaluate ∧
    FPTComputable M (byPalette fun q : Input => q.1.1) (counts (reduced emitter)) ∧
    FPTComputable M (byPalette fun q : Query => q.1.1) (walk (reduced emitter)) ∧
    FPTComputable M (byPalette fun q : PosetCode × Source × Binary.Word => q.2.1.1)
      (optimal (reduced emitter)) := by
  obtain ⟨binsCost,walkCost,listCost⟩ := indexing_time (M := M)
  let g := fun k => allowance (k+2)
  exact ⟨fpt_of_charge (fun q : ℕ × Tape => q.1) allowance (evaluate_time (M := M)),
    fpt_of_charge (fun q : Input => q.1.1) g binsCost,
    fpt_of_charge (fun q : Query => q.1.1) g walkCost,
    fpt_of_charge (fun q : PosetCode × Source × Binary.Word => q.2.1.1) g listCost⟩

end
end HasseJump.Clique.Slots.Syntax.Compiler
