import MathProofs.DyadicRank.CycleKernel

/-! Restricted walk sums as homomorphism sums of quotient graphs. A block map
sends the positions of a closed walk to the vertices of a graph on `Fin m`.
Suppose the equations of a shape join each position to a chosen position of
its block and never leave a block, and the graph lists each pair of blocks met
by consecutive positions exactly once. Then the walk sum restricted by the
equations is the homomorphism sum of the graph, for a symmetric matrix with
idempotent entries. `Folds` collects these finite conditions, which a kernel
decision checks for each shape. -/
noncomputable section
namespace DyadicRank.CycleKernel
open Finset

variable {k m : ℕ} {V : Type}

/-- The homomorphism sum of the graph on `Fin m` with the listed edges. -/
def ghom [Fintype V] (A : Mat V) (E : List (Fin m × Fin m)) : ℚ :=
  ∑ z : Fin m → V, (E.map fun e => A (z e.1) (z e.2)).prod

/-- The block map `blk`, with a chosen position `rep q` in each block `q`, folds the
equations `cs` onto the edges `E`. -/
def Folds (cs : List (ZMod k × ZMod k)) (blk : ZMod k → Fin m) (rep : Fin m → ZMod k)
    (E : List (Fin m × Fin m)) : Prop :=
  (∀ q, blk (rep q) = q) ∧ (∀ i, rep (blk i) = i ∨ (rep (blk i), i) ∈ cs) ∧
    (∀ c ∈ cs, blk c.1 = blk c.2) ∧ (∀ i, (blk i, blk (i+1)) ∈ E ∨ (blk (i+1), blk i) ∈ E) ∧
    (∀ e ∈ E, ∃ i, (blk i, blk (i+1)) = e ∨ (blk (i+1), blk i) = e) ∧
    E.Pairwise fun e f => e ≠ f ∧ e ≠ f.swap

/-- The six conditions are decided one by one. Instance search does not find this
conjunction within its default size limit, so the instance assembles it explicitly. -/
instance [NeZero k] (cs : List (ZMod k × ZMod k)) (blk : ZMod k → Fin m)
    (rep : Fin m → ZMod k) (E : List (Fin m × Fin m)) : Decidable (Folds cs blk rep E) :=
  @instDecidableAnd _ _ inferInstance <| @instDecidableAnd _ _ inferInstance <|
    @instDecidableAnd _ _ inferInstance <| @instDecidableAnd _ _ inferInstance <|
      @instDecidableAnd _ _ inferInstance inferInstance

/-- With symmetric idempotent entries, a closed walk through the blocks weighs as much as
the graph, each edge counted once. -/
theorem walk_folds [NeZero k] (A : Mat V) (hA : ∀ a b, A b a = A a b)
    (hI : ∀ a b, A a b * A a b = A a b) {blk : ZMod k → Fin m} {E : List (Fin m × Fin m)}
    (hc : ∀ i, (blk i, blk (i+1)) ∈ E ∨ (blk (i+1), blk i) ∈ E)
    (hu : ∀ e ∈ E, ∃ i, (blk i, blk (i+1)) = e ∨ (blk (i+1), blk i) = e)
    (hs : E.Pairwise fun e f => e ≠ f ∧ e ≠ f.swap) (z : Fin m → V) :
    walk A (z ∘ blk) = (E.map fun e => A (z e.1) (z e.2)).prod := by
  let f : Sym2 (Fin m) → ℚ := Sym2.lift ⟨fun a b => A (z a) (z b), fun a b => hA (z b) (z a)⟩
  have hf : ∀ e : Fin m × Fin m, f s(e.1, e.2) = A (z e.1) (z e.2) := fun _ => rfl
  have hidem : ∀ t, IsIdempotentElem (f t) := by
    intro t
    induction t using Sym2.ind with
    | h a b => exact hI (z a) (z b)
  have hw : walk A (z ∘ blk) = ∏ i, f s(blk i, blk (i+1)) := by
    simp only [walk, Function.comp_apply]
    rfl
  have himg : (univ.image fun i => s(blk i, blk (i+1))) =
      (E.map fun e => s(e.1, e.2)).toFinset := by
    ext t
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      rcases hc i with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨i, h | h⟩ := hu e he
      · exact ⟨i, by rw [← h]⟩
      · exact ⟨i, by rw [← h]; exact Sym2.eq_swap⟩
  have hnd : (E.map fun e => s(e.1, e.2)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hs.imp fun {e g} h hg => ?_
    rcases Sym2.mk_eq_mk_iff.mp hg with h' | h'
    · exact h.1 h'
    · exact h.2 h'
  rw [hw, prod_comp]
  rw [prod_congr rfl fun t ht => (hidem t).pow_eq (by
    obtain ⟨i, -, rfl⟩ := mem_image.mp ht
    exact (card_pos.mpr ⟨i, by simp⟩).ne')]
  rw [himg, List.prod_toFinset _ hnd, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun e _ => hf e)

/-- The restricted walk sum of a folded shape is the homomorphism sum of its graph. -/
theorem hom_folds [NeZero k] [Fintype V] [DecidableEq V] (A : Mat V)
    (hA : ∀ a b, A b a = A a b) (hI : ∀ a b, A a b * A a b = A a b)
    {cs : List (ZMod k × ZMod k)} {blk : ZMod k → Fin m} {rep : Fin m → ZMod k}
    {E : List (Fin m × Fin m)} (h : Folds cs blk rep E) : hom A cs = ghom A E := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hfix : ∀ x : ZMod k → V, holds x cs = true → (x ∘ rep) ∘ blk = x := by
    intro x hx
    simp only [holds, List.all_eq_true, decide_eq_true_eq] at hx
    funext i
    rcases h2 i with e | e
    · simp [e]
    · exact hx _ e
  unfold hom ghom
  rw [← sum_filter]
  refine sum_nbij' (fun x => x ∘ rep) (fun z => z ∘ blk) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
  · intro z _
    simp only [mem_filter, mem_univ, true_and, holds, List.all_eq_true, decide_eq_true_eq]
    intro c hc
    simp [h3 c hc]
  · intro x hx
    exact hfix x (mem_filter.mp hx).2
  · intro z _
    funext q
    simp [h1]
  · intro x hx
    exact (congrArg (walk A) (hfix x (mem_filter.mp hx).2)).symm.trans
      (walk_folds A hA hI h4 h5 h6 (x ∘ rep))

end DyadicRank.CycleKernel
