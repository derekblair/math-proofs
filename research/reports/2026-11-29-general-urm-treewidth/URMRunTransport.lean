import URMNumbering

namespace URMForestLift.Reduction
variable {E F U V W D : Type} [LinearOrder W]
    {p : E → V × V} {w : E → W} {q : F → V × V} {v : F → W}
    {a : E → Prop} {c : F → Prop} {s : E → Prop}

/-- Extend decisions by false on all inactive occurrence names. -/
theorem name_run (name : E ≃ Subtype c)
    (run : Greedy (fun i => q (name i).val) (fun i => v (name i).val) s) :
    ∃ t, On q v c t ∧ ∀ i, t (name i).val ↔ s i := by
  let t := fun j => ∃ i, (name i).val = j ∧ s i
  have sub (j) : t j → c j := by
    rintro ⟨i,rfl,_⟩
    exact (name i).property
  have agree (i) : t (name i).val ↔ s i := by
    refine ⟨?_,fun h => ⟨i,rfl,h⟩⟩
    rintro ⟨j,eq,h⟩
    exact name.injective (Subtype.ext eq) ▸ h
  refine ⟨t,(on_iff sub).mpr ?_,agree⟩
  have eq : (fun j : Subtype c => t j.val) = s ∘ name.symm := by
    funext j
    obtain ⟨i,rfl⟩ := name.surjective j
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact propext (agree i)
  rw [eq]
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using
    renameGreedy name.symm.bijective run

/-- Pass an actual forest along a bijection on its live input names.
This keeps the chosen ties, including decisions on unselected edges. -/
theorem On.relabel (run : On p w a s) (name : Subtype a ≃ Subtype c)
    (ends : ∀ i : Subtype a, p i.val = q (name i).val)
    (score : ∀ i : Subtype a, w i.val = v (name i).val) :
    ∃ t, On q v c t ∧ ∀ i : Subtype a, t (name i).val ↔ s i.val := by
  have h := (on_iff run.sub).mp run
  have h₁ : (fun i : Subtype a => p i.val) = fun i => q (name i).val := funext ends
  have h₂ : (fun i : Subtype a => w i.val) = fun i => v (name i).val := funext score
  rw [h₁,h₂] at h
  exact name_run name h

/-- Compare endpoint names in a common larger type. The ambient graph
can be empty or smaller than the reserved bag block. -/
theorem unpad {u : E → U × U} (j : U ↪ D)
    (run : Greedy (fun i => (u i).map j j) w s) : Greedy u w s := by
  have test (r : E → Prop) := mappedTest (p := u) (q := fun i => (u i).map j j)
    (f := id) (g := j) (fun _ => .inl rfl) j.injective (s := r) (r := r) (by simp)
  exact ⟨fun i hi path => run.bridge i hi ((test _ i).mp path),
    fun i => (test _ i).mpr (run.span i)⟩

namespace Numbering
variable {m : ℕ} [LinearOrder V] [Fintype V]
    (P : Fin m → V × V) (W₀ : Fin m → ℕ ×ₗ Bool)

def decision (i : Fin m) :=
  i ∈ accepted P W₀ (fun e => e ∈ (Finset.univ : Finset (Fin m)))

/-- Deliver the actual numbered scan on semantic occurrences. The
semantic scores need only preserve comparisons used in the span proof.
In particular the input ranks need not equal the integer codes. -/
theorem deliver {Q : E → U × U} {v : E → W} (name : Fin m ≃ Subtype a)
    (slot : V ↪ D) (original : U ↪ D)
    (ends : ∀ i, Same ((P i).map slot slot) ((Q (name i).val).map original original))
    (order : ∀ i j, W₀ i ≤ W₀ j → v (name i).val ≤ v (name j).val) :
    ∃ t, On Q v a t ∧ ∀ i, t (name i).val ↔ decision P W₀ i := by
  have scan := accepted_on P W₀ (fun e => e ∈ (Finset.univ : Finset (Fin m)))
  let u := fun i => Q (name i).val
  let score := fun i => v (name i).val
  have numbered : Greedy P score (decision P W₀) := by
    refine ⟨scan.forest,fun i => ?_⟩
    exact transport id (fun e he => direct e ⟨he.1,order i e he.2⟩)
      (scan.span i (Finset.mem_univ _))
  apply name_run name
  apply unpad (u := u) original
  exact (reframe (p := P) (q := fun i => (u i).map original original)
    score slot.injective ends).greedy _ numbered

end Numbering
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.name_run
#print axioms URMForestLift.Reduction.On.relabel
#print axioms URMForestLift.Reduction.unpad
#print axioms URMForestLift.Reduction.Numbering.deliver
