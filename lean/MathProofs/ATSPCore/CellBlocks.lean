import MathProofs.ATSPCore.CellMachine

/-! Blocks on cells. A conjunction of literal tests accumulates in the cell
that keeps it, so a test needs no cell beyond its target. A list of blocks on
mutually disjoint cells composes: when every block runs from any store, writes
only its own cells and fixes their values from cells no block writes, the list
runs within one block's time per element and leaves every block's values. -/
namespace ATSPCore.Cells

variable {A α γ : Type}

/-- A running conjunction. -/
def allOf : List α → (α → Bool) → Bool
  | [], _ => true
  | b :: l, P => P b && allOf l P

lemma allOf_congr {l : List α} {P Q : α → Bool} (h : ∀ b ∈ l, P b = Q b) :
    allOf l P = allOf l Q := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [allOf]
    rw [h b (List.mem_cons_self ..), ih fun c hc => h c (List.mem_cons_of_mem _ hc)]

lemma allOf_true {l : List α} {P : α → Bool} : allOf l P = true ↔ ∀ b ∈ l, P b = true := by
  induction l with
  | nil => simp [allOf]
  | cons b l ih =>
    rw [List.forall_mem_cons]
    simp only [allOf, Bool.and_eq_true, ih]

/-- Clear the cell `acc`, then conjoin into it the tests `s (src b) = lit b`. -/
def andLits (acc : A) (l : List α) (src : α → A) (lit : α → Bool) : Cmd A :=
  .seq (put true acc) (each l fun b => .gate (fun r v => r && (v = lit b)) acc (src b) acc)

section
variable [DecidableEq A]

theorem each_andLits (acc : A) (l : List α) (src : α → A) (lit : α → Bool)
    (hs : ∀ b ∈ l, src b ≠ acc) (s : Store A) :
    ∃ s', Runs (each l fun b => .gate (fun r v => r && (v = lit b)) acc (src b) acc) s s' l.length ∧
      s' acc = (s acc && allOf l (fun b => decide (s (src b) = lit b))) ∧
      ∀ z, z ≠ acc → s' z = s z := by
  induction l generalizing s with
  | nil => exact ⟨s, Runs.nop s, by simp [allOf], fun _ _ => rfl⟩
  | cons b l ih =>
    let s₁ := Function.update s acc (s acc && decide (s (src b) = lit b))
    have e₁ (c : α) (hc : c ∈ l) : s₁ (src c) = s (src c) :=
      Function.update_of_ne (hs c (List.mem_cons_of_mem _ hc)) ..
    obtain ⟨s', run, val, keep⟩ := ih (fun c hc => hs c (List.mem_cons_of_mem _ hc)) s₁
    have hacc : s₁ acc = (s acc && decide (s (src b) = lit b)) := Function.update_self ..
    refine ⟨s', (Runs.gate (fun r v => r && (v = lit b)) acc (src b) acc s).seq run |>.cast (by
      simp only [List.length_cons]; omega), ?_, fun z hz => ?_⟩
    · rw [val, allOf_congr (fun c hc => by rw [e₁ c hc]), hacc]
      simp only [allOf]
      exact Bool.and_assoc _ _ _
    · rw [keep z hz]
      exact Function.update_of_ne hz ..

theorem run_andLits (acc : A) (l : List α) (src : α → A) (lit : α → Bool)
    (hs : ∀ b ∈ l, src b ≠ acc) (s : Store A) :
    ∃ s', Runs (andLits acc l src lit) s s' (l.length + 1) ∧
      s' acc = allOf l (fun b => decide (s (src b) = lit b)) ∧ ∀ z, z ≠ acc → s' z = s z := by
  obtain ⟨s', run, val, keep⟩ := each_andLits acc l src lit hs (Function.update s acc true)
  refine ⟨s', ((run_put true acc s).seq run).cast (by omega), ?_,
    fun z hz => ?_⟩
  · rw [val, Function.update_self, Bool.true_and,
      allOf_congr (fun c hc => by rw [Function.update_of_ne (hs c hc)])]
  · rw [keep z hz]
    exact Function.update_of_ne hz ..

/-- A list of copy gates with distinct targets that are nobody's source. -/
theorem copies_run (l : List γ) (src tgt : γ → A) (nd : l.Nodup)
    (inj : ∀ x y, tgt x = tgt y → x = y) (far : ∀ x y, tgt x ≠ src y) (s : Store A) :
    ∃ s', Runs (each l fun x => copy (src x) (tgt x)) s s' l.length ∧
      (∀ x ∈ l, s' (tgt x) = s (src x)) ∧ ∀ z, (∀ x ∈ l, tgt x ≠ z) → s' z = s z := by
  obtain ⟨s', run, val, keep⟩ := each_gates l (fun _ a _ => a) src src tgt nd
    (fun x _ y _ ne => ⟨fun h => ne (inj x y h), far x y, far x y⟩) s
  exact ⟨s', run, fun x hx => val x hx, fun z hz => keep z hz⟩

/-- A list of blocks, each on its own cells `own x`. Every block runs from any
store within `τ` steps, changes nothing outside `own x` and fixes the cells of
`own x` to `g x s`, a value that depends only on cells outside all the `own`
cells. The list then runs within `τ` steps per element and fixes every block's
cells from the store it started from. -/
theorem each_blocks (l : List γ) (f : γ → Cmd A) (own : γ → Finset A) (τ : ℕ)
    (g : γ → Store A → A → Bool) (nd : l.Nodup)
    (h : ∀ x ∈ l, ∀ s : Store A, ∃ s' t, Runs (f x) s s' t ∧ t ≤ τ ∧
      (∀ z, z ∉ own x → s' z = s z) ∧ ∀ z ∈ own x, s' z = g x s z)
    (gcongr : ∀ x ∈ l, ∀ s t : Store A, (∀ z, (∀ y ∈ l, z ∉ own y) → s z = t z) →
      ∀ z, g x s z = g x t z)
    (apart : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ own x, z ∉ own y) (s : Store A) :
    ∃ s' t, Runs (each l f) s s' t ∧ t ≤ l.length * τ ∧
      (∀ z, (∀ x ∈ l, z ∉ own x) → s' z = s z) ∧ ∀ x ∈ l, ∀ z ∈ own x, s' z = g x s z := by
  suffices H : ∀ (l : List γ), l.Nodup →
      (∀ x ∈ l, ∀ s : Store A, ∃ s' t, Runs (f x) s s' t ∧ t ≤ τ ∧
        (∀ z, z ∉ own x → s' z = s z) ∧ ∀ z ∈ own x, s' z = g x s z) →
      (∀ x ∈ l, ∀ s t : Store A, (∀ z, (∀ y ∈ l, z ∉ own y) → s z = t z) →
        ∀ z, g x s z = g x t z) →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ own x, z ∉ own y) →
      ∀ s : Store A, ∃ s' t, Runs (each l f) s s' t ∧ t ≤ l.length * τ ∧
        (∀ z, (∀ x ∈ l, z ∉ own x) → s' z = s z) ∧ ∀ x ∈ l, ∀ z ∈ own x, s' z = g x s z by
    exact H l nd h gcongr apart s
  intro l
  induction l with
  | nil =>
    intro _ _ _ _ s
    exact ⟨s, 0, Runs.nop s, by simp, fun _ _ => rfl, by simp⟩
  | cons x l ih =>
    intro nd h gcongr apart s
    obtain ⟨nx, ndl⟩ := List.nodup_cons.mp nd
    have hm : ∀ y ∈ l, ∀ s : Store A, ∃ s' t, Runs (f y) s s' t ∧ t ≤ τ ∧
        (∀ z, z ∉ own y → s' z = s z) ∧ ∀ z ∈ own y, s' z = g y s z :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have gcm : ∀ y ∈ l, ∀ s t : Store A, (∀ z, (∀ y' ∈ l, z ∉ own y') → s z = t z) →
        ∀ z, g y s z = g y t z :=
      fun y hy s t hz z => gcongr y (List.mem_cons_of_mem _ hy) s t
        (fun z' hz' => hz z' fun w hw => hz' w (List.mem_cons_of_mem _ hw)) z
    have apm : ∀ x' ∈ l, ∀ y ∈ l, x' ≠ y → ∀ z ∈ own x', z ∉ own y :=
      fun x' hx y hy ne => apart x' (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) ne
    obtain ⟨s₁, u₁, run₁, hu₁, keep₁, val₁⟩ := h x (List.mem_cons_self ..) s
    obtain ⟨s', u, run, hu, keep, val⟩ := ih ndl hm gcm apm s₁
    refine ⟨s', u₁ + u, run₁.seq run, ?_, ?_, ?_⟩
    · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · intro z hz
      rw [keep z fun y hy => hz y (List.mem_cons_of_mem _ hy)]
      exact keep₁ z fun m => hz x (List.mem_cons_self ..) m
    · intro y hy z hz
      rcases List.mem_cons.mp hy with rfl | hyL
      · rw [← val₁ z hz]
        exact keep z fun w hw => apart _ (List.mem_cons_self ..) w (List.mem_cons_of_mem _ hw)
          (fun h => nx (h ▸ hw)) z hz
      have ne : y ≠ x := fun h => nx (h ▸ hyL)
      rw [val y hyL z hz, gcongr y (List.mem_cons_of_mem _ hyL) s₁ s
        (fun z' hz' => keep₁ z' (hz' x (List.mem_cons_self ..))) z]

end

end ATSPCore.Cells
