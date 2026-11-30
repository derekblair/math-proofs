import MedianSplitBudget

namespace SumnerMedian

variable {P I V : Type*} [DecidableEq V]

theorem stemPool_subset (arc : V → V → Bool) (host : Finset V) (dir : Direction) (v : V) :
    StemPool arc host dir v ⊆ host := by
  cases dir <;> exact Finset.filter_subset _ _

theorem embedSplitBranchBudgets
    (C : I → Type*) [∀ i, Fintype (C i)]
    (pArc : P → P → Prop) (cArc : ∀ i, C i → C i → Prop)
    (atSpine : I → P) (root : ∀ i, C i) (dir : I → Direction)
    (arc : V → V → Bool) (spine : P → V) (left right : Finset V)
    (need : I → ℕ) (L R : List I) (ndL : L.Nodup) (ndR : R.Nodup)
    (coverL : ∀ i, dir i = .inward → i ∈ L)
    (coverR : ∀ i, dir i = .outward → i ∈ R)
    (lr : Disjoint left right)
    (spineL : ∀ x, spine x ∉ left) (spineR : ∀ x, spine x ∉ right)
    (spineInj : Function.Injective spine)
    (spineArcs : ∀ x y, pArc x y → arc (spine x) (spine y) = true)
    (budgetL : IndexBudget (fun i => StemPool arc left .inward (spine (atSpine i)))
      need (fun i => Fintype.card (C i)) 0 L)
    (budgetR : IndexBudget (fun i => StemPool arc right .outward (spine (atSpine i)))
      need (fun i => Fintype.card (C i)) 0 R)
    (localFit : ∀ i (q : Finset V), need i ≤ q.card →
      ∃ f : C i → V, Function.Injective f ∧ (∀ x, f x ∈ q) ∧
        ∀ x y, cArc i x y → arc (f x) (f y) = true) :
    ∃ f : PatternVertex C (P := P) → V, Function.Injective f ∧
      (∀ x y, PatternArc C pArc cArc atSpine root dir x y → arc (f x) (f y) = true) ∧
      ∀ x, f (.inl x) = spine x := by
  classical
  let hosts (i : I) := match dir i with | .inward => left | .outward => right
  let Good (i : I) (s : Finset V) := ∃ f : C i → V, Function.Injective f ∧
      (∀ x, f x ∈ s) ∧ ∀ x y, cArc i x y → arc (f x) (f y) = true
  have fit (pool : I → Finset V) : ∀ i q, q ⊆ pool i → need i ≤ q.card →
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
  let lp := fun i => StemPool arc left .inward (spine (atSpine i))
  let rp := fun i => StemPool arc right .outward (spine (atSpine i))
  obtain ⟨ls,lok,lpair⟩ := allocateIndex lp need _ Good (fit lp) L ndL ∅ budgetL
  obtain ⟨rs,rok,rpair⟩ := allocateIndex rp need _ Good (fit rp) R ndR ∅ budgetR
  let chosen (i : I) := match dir i with | .inward => ls i | .outward => rs i
  have leftOK {i} (h : dir i = .inward) : chosen i = ls i := by simp [chosen,h]
  have rightOK {i} (h : dir i = .outward) : chosen i = rs i := by simp [chosen,h]
  have stemReady (i : I) :
      chosen i ⊆ StemPool arc (hosts i) (dir i) (spine (atSpine i)) ∧ Good i (chosen i) := by
    cases h : dir i with
    | inward =>
      rw [leftOK h]
      simp only [hosts, h]
      exact ⟨Finset.Subset.trans (lok i (coverL i h)).1 Finset.sdiff_subset, (lok i (coverL i h)).2⟩
    | outward =>
      rw [rightOK h]
      simp only [hosts, h]
      exact ⟨Finset.Subset.trans (rok i (coverR i h)).1 Finset.sdiff_subset, (rok i (coverR i h)).2⟩
  have onHost (i : I) : chosen i ⊆ hosts i :=
    Finset.Subset.trans (stemReady i).1 (stemPool_subset _ _ _ _)
  have apart (i j : I) (hne : i ≠ j) : Disjoint (chosen i) (chosen j) := by
    cases hi : dir i <;> cases hj : dir j
    · rw [leftOK hi,leftOK hj]
      exact lpair i (coverL i hi) j (coverL j hj) hne
    · exact Finset.disjoint_left.mpr (fun x hx hy =>
        Finset.disjoint_left.mp lr (by simpa [hosts,hi] using onHost i hx)
          (by simpa [hosts,hj] using onHost j hy))
    · exact Finset.disjoint_left.mpr (fun x hx hy =>
        Finset.disjoint_left.mp lr (by simpa [hosts,hj] using onHost j hy)
          (by simpa [hosts,hi] using onHost i hx))
    · rw [rightOK hi,rightOK hj]
      exact rpair i (coverR i hi) j (coverR j hj) hne
  have avoids (i : I) (x : P) : spine x ∉ chosen i := by
    intro hx
    have hh := onHost i hx
    cases hi : dir i
    · exact spineL x (by simpa [hosts,hi] using hh)
    · exact spineR x (by simpa [hosts,hi] using hh)
  choose branch hI hM hA using (fun i => (stemReady i).2)
  obtain ⟨f,hf,ha,hsp,_⟩ := glueIndexed C pArc cArc atSpine root dir arc spine branch
    hosts chosen spineInj hI apart hM avoids (fun i => (stemReady i).1) spineArcs hA
  exact ⟨f,hf,ha,hsp⟩

#print axioms embedSplitBranchBudgets
end SumnerMedian
