import MedianIndexedAllocation

namespace SumnerMedian

variable {P I V : Type*} [DecidableEq V]

theorem embedWithBranchBudgets
    (C : I → Type*) [∀ i, Fintype (C i)]
    (pArc : P → P → Prop) (cArc : ∀ i, C i → C i → Prop)
    (atSpine : I → P) (root : ∀ i, C i) (dir : I → Direction)
    (arc : V → V → Bool) (spine : P → V) (hosts : I → Finset V)
    (need : I → ℕ) (order : List I) (nodup : order.Nodup)
    (covers : ∀ i, i ∈ order) (reserve : Finset V)
    (spineReserved : ∀ p, spine p ∈ reserve)
    (spineInj : Function.Injective spine)
    (spineArcs : ∀ x y, pArc x y → arc (spine x) (spine y) = true)
    (budget : IndexBudget (fun i => StemPool arc (hosts i) (dir i) (spine (atSpine i)))
      need (fun i => Fintype.card (C i)) reserve.card order)
    (localFit : ∀ i (q : Finset V), need i ≤ q.card →
      ∃ f : C i → V, Function.Injective f ∧ (∀ x, f x ∈ q) ∧
        ∀ x y, cArc i x y → arc (f x) (f y) = true) :
    ∃ f : PatternVertex C (P := P) → V, Function.Injective f ∧
      (∀ x y, PatternArc C pArc cArc atSpine root dir x y → arc (f x) (f y) = true) ∧
      ∀ x, f (.inl x) = spine x := by
  classical
  let pool i := StemPool arc (hosts i) (dir i) (spine (atSpine i))
  let Good (i : I) (s : Finset V) := ∃ f : C i → V, Function.Injective f ∧
      (∀ x, f x ∈ s) ∧ ∀ x y, cArc i x y → arc (f x) (f y) = true
  have fit : ∀ i q, q ⊆ pool i → need i ≤ q.card →
      ∃ chosen : Finset V, chosen ⊆ q ∧ chosen.card = Fintype.card (C i) ∧ Good i chosen := by
    intro i q _ h
    obtain ⟨f,hi,hq,he⟩ := localFit i q h
    refine ⟨Finset.univ.image f, ?_, ?_, f, hi, ?_, he⟩
    · intro x hx
      obtain ⟨y, _,rfl⟩ := Finset.mem_image.mp hx
      exact hq y
    · rw [Finset.card_image_of_injective _ hi, Finset.card_univ]
    · intro x
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩
  obtain ⟨chosen,hgood,hpair⟩ := allocateIndex pool need _ Good fit order nodup reserve budget
  have ready : ∀ i, Good i (chosen i) := fun i => (hgood i (covers i)).2
  choose branch hi hm he using ready
  obtain ⟨f,hf,ha,hspine,_⟩ := glueIndexed C pArc cArc atSpine root dir arc spine branch
    hosts chosen spineInj hi (fun i j => hpair i (covers i) j (covers j)) hm
    (fun i p hp => (Finset.mem_sdiff.mp ((hgood i (covers i)).1 hp)).2 (spineReserved p))
    (fun i x hx => (Finset.mem_sdiff.mp ((hgood i (covers i)).1 hx)).1)
    spineArcs he
  exact ⟨f,hf,ha,hspine⟩

#print axioms embedWithBranchBudgets
end SumnerMedian
