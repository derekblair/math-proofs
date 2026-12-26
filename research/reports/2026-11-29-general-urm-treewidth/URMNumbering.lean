import URMSlots

namespace URMForestLift.Reduction
open Finset

namespace Numbering

/-- Interpret the ranks of an aligned code as rationals. -/
def rational (x : ℕ ×ₗ Bool) : ℚ ×ₗ Bool := toLex (((ofLex x).1 : ℚ),(ofLex x).2)

theorem rational_strict : StrictMono rational := by
  intro x y h
  rw [Prod.Lex.lt_iff] at h
  apply Prod.Lex.toLex_lt_toLex.mpr
  exact h.imp (fun z => Nat.cast_lt.mpr z) (fun z => ⟨by rw [z.1],z.2⟩)

variable {E F V U : Type} {m : ℕ}

def tagged (r : Tree E U) : (↥r.edges ⊕ F) ≃ Subtype (active r : E ⊕ F → Prop) where
  toFun
    | .inl i => ⟨.inl i.val,i.property⟩
    | .inr j => ⟨.inr j,trivial⟩
  invFun
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr j,_⟩ => .inr j
  left_inv := by rintro (i|j) <;> rfl
  right_inv := by rintro ⟨i|j,h⟩ <;> rfl

variable (p : Fin m → V × V) (w : Fin m → ℕ ×ₗ Bool)
    [LinearOrder V] [Fintype V]

theorem rational_scan :
    Greedy p (rational ∘ w)
      (fun e => e ∈ accepted p w (fun j => j ∈ (univ : Finset (Fin m)))) := by
  have run := accepted_on p w (fun j => j ∈ (univ : Finset (Fin m)))
  refine ⟨run.forest,fun i => ?_⟩
  exact transport id (fun e he => direct e ⟨he.1,rational_strict.monotone he.2⟩)
    (run.span i (mem_univ _))

/-- Compare the actual numbered scan to an independent run on a larger
ambient type. Only live occurrences must be numbered. Extra isolated
vertices in the semantic graph do not need names in the row. -/
theorem scan_iff {q : E → U × U} {v : E → ℚ ×ₗ Bool} {a s : E → Prop}
    (run : On q v a s) (name : Fin m ≃ Subtype a) (vertex : V ↪ U)
    (ends : ∀ i, Same ((p i).map vertex vertex) (q (name i).val))
    (score : ∀ i, v (name i).val = rational (w i)) :
    (∀ i, (ofLex (w i)).2 = false →
      i ∈ accepted p w (fun j => j ∈ (univ : Finset (Fin m)))) ↔
    ∀ e, a e → (ofLex (v e)).2 = false → s e := by
  let P := fun i => q (name i).val
  let W := fun i => v (name i).val
  let kept := fun e => e ∈ accepted p w (fun j => j ∈ (univ : Finset (Fin m)))
  have localRun : Greedy P W kept := by
    have eq : W = rational ∘ w := funext score
    rw [eq]
    exact (reframe (p := p) (q := P) _ vertex.injective ends).greedy _ (rational_scan p w)
  -- Rename on the live subtype before reducing the projections in P and W.
  have live := (on_iff run.sub).mp run
  have numbered := renameGreedy (f := name) name.bijective live
  have other : Greedy P W (fun i => s (name i).val) := numbered
  have loss := tieLoss localRun other (fun z => (ofLex z).2 = false)
  constructor
  · intro ok e he sel
    by_contra no
    obtain ⟨i,ei⟩ := name.surjective ⟨e,he⟩
    have eq : (name i).val = e := congrArg Subtype.val ei
    obtain ⟨j,hj,h⟩ := loss.mpr ⟨i,by rw [eq]; exact no,by unfold W; rw [eq]; exact sel⟩
    unfold W at h
    rw [score] at h
    exact hj (ok j h)
  · intro ok i sel
    by_contra no
    have h : (ofLex (W i)).2 = false := by
      unfold W
      rw [score]
      exact sel
    obtain ⟨j,hj,hj'⟩ := loss.mp ⟨i,no,h⟩
    exact hj (ok _ (name j).property hj')

end Numbering
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Numbering.rational_strict
#print axioms URMForestLift.Reduction.Numbering.rational_scan
#print axioms URMForestLift.Reduction.Numbering.scan_iff
