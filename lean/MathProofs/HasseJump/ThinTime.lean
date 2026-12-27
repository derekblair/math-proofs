import MathProofs.HasseJump.ThinMachine

/-! # One-call lower bounds for supplied linear expressions

The premise is a lower bound for thin Hitting Set in the same model.
Both the number of available colours and any smaller parameter work.
No monotonicity of the solver's parameter factor is required.
-/

namespace HasseJump.Thin
open HasseTreedepth Param SixCycle

variable {M : CostModel} {d : Bool} {measure param : Query d → ℕ}

theorem fast_of_call {A Y : Type} [Code A] [Code Y] (make : Grid → A)
    {measure param : A → ℕ} {solve : A → Y}
    (sz : PolyIn (fun x : Grid => measure (make x) + 1) Grid.size)
    (small : ∀ x : Grid, param (make x) ≤ 8*x.q+7)
    (reduce : ∀ {t}, M.Runs solve t →
      ∃ p, PolyIn p Grid.size ∧ M.Runs Grid.answer (fun x => p x + t (make x)))
    (fast : Fast M solve measure param) : Fast M Grid.answer Grid.size Grid.q := by
  obtain ⟨t,f,e,run,hf,bound⟩ := fast
  obtain ⟨p,⟨C,a,cost⟩,machine⟩ := reduce run
  obtain ⟨B,b,limit⟩ := sz
  refine ⟨_,_,a+b*e,machine,hf.peak.peak.peak.affine C (B^e),fun x => ?_⟩
  exact (Nat.add_le_add (cost x) (bound (make x))).trans
    (call_bound f (small x) (limit x) C a e)

theorem fast_of_value
    (sz : PolyIn (fun x : Grid => measure (x.query d) + 1) Grid.size)
    (small : ∀ x : Grid, param (x.query d) ≤ 8*x.q+7)
    (fast : Fast M value measure param) : Fast M Grid.answer Grid.size Grid.q :=
  fast_of_call (fun x => x.query d) sz small Grid.runs_value fast

theorem fast_of_order {solve : Query d → List ℕ} (ok : Optimal solve)
    (sz : PolyIn (fun x : Grid => measure (x.query d) + 1) Grid.size)
    (small : ∀ x : Grid, param (x.query d) ≤ 8*x.q+7)
    (fast : Fast M solve measure param) : Fast M Grid.answer Grid.size Grid.q :=
  fast_of_call (fun x => x.query d) sz small (Grid.runs_order ok) fast

def Excluded (M : CostModel) {d : Bool} (measure param : Query d → ℕ) : Prop :=
  (¬ BinaryTime M value measure param) ∧
    ∀ solve : Query d → List ℕ, Optimal solve → ¬ BinaryTime M solve measure param

theorem lower_of_size
    (sourceBound : ¬ BinaryTime M Grid.answer Grid.size Grid.q)
    (sz : PolyIn (fun x : Grid => measure (x.query d) + 1) Grid.size)
    (small : ∀ x : Grid, param (x.query d) ≤ 8*x.q+7) : Excluded M measure param := by
  have no : ¬ Fast M Grid.answer Grid.size Grid.q :=
    fun h => sourceBound ((fast_iff_binary M _ _ _).mp h)
  exact ⟨fun h => no (fast_of_value sz small ((fast_iff_binary M _ _ _).mpr h)),
    fun solve ok h => no (fast_of_order ok sz small ((fast_iff_binary M _ _ _).mpr h))⟩

/-- The size can count vertices plus instructions, or all nodes of
the encoded input including the order matrix and the palette. -/
theorem binary_lower (sourceBound : ¬ BinaryTime M Grid.answer Grid.size Grid.q) (d : Bool) :
    Excluded M (volume (d := d)) width ∧ Excluded M (csize (α := Query d)) width := by
  have k (x : Grid) : width (x.query d) ≤ 8*x.q+7 := le_rfl
  exact ⟨lower_of_size sourceBound ⟨98,8,fun x => x.volume_le d⟩ k,
    lower_of_size sourceBound ((Grid.coded_size d).add (PolyIn.const 1)) k⟩

end HasseJump.Thin
