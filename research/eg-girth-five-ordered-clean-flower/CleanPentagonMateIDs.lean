namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem clean_pent_mates_distinct (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b, (a,b)∈rawPairs (r i)→G.Adj a b)
    (i : I) (pent : (r i).length=5) (simple : (r i).Nodup)
    (mate : Slot r→Slot r) (distinct : ∀ s, mate s≠s)
    (physical : ∀ s, samePhysicalSide r s (mate s))
    (proper : ∀ j, j≠i → (r j).length=6 → ProperFaces (r i) (r j))
    (clean : ∀ k : Fin (r i).length, (r (mate ⟨i,k⟩).1).length=6) :
    (∀ k : Fin (r i).length, (mate ⟨i,k⟩).1≠i) ∧
    Function.Injective (fun k : Fin (r i).length => (mate ⟨i,k⟩).1) := by
  have neq (k : Fin (r i).length) : (mate ⟨i,k⟩).1≠i := by
    intro h
    exact distinct ⟨i,k⟩ (one_pent_occurrence r pent simple h (physical ⟨i,k⟩))
  refine ⟨neq,?_⟩
  intro k l hk
  change (mate (⟨i,k⟩ : Slot r)).1 = (mate (⟨i,l⟩ : Slot r)).1 at hk
  obtain ⟨a,b,hka,hkb⟩ := physical ⟨i,k⟩
  obtain ⟨c,d,hla,hlb⟩ := physical ⟨i,l⟩
  let j := (mate ⟨i,k⟩).1
  have pab : Touch (r i) a b := .inl (List.mem_of_getElem? hka)
  have pcd : Touch (r i) c d := .inl (List.mem_of_getElem? hla)
  have jad : Touch (r j) a b := by
    rcases hkb with h|h
    · exact .inl (List.mem_of_getElem? h)
    · exact .inr (List.mem_of_getElem? h)
  have jcd : Touch (r j) c d := by
    change Touch (r (mate ⟨i,k⟩).1) c d
    rw [hk]
    rcases hlb with h|h
    · exact .inl (List.mem_of_getElem? h)
    · exact .inr (List.mem_of_getElem? h)
  have ta := touch_mem _ _ _ pab
  have tc := touch_mem _ _ _ pcd
  have ua := touch_mem _ _ _ jad
  have uc := touch_mem _ _ _ jcd
  have ab := (adj i a b (List.mem_of_getElem? hka)).ne
  have cd := (adj i c d (List.mem_of_getElem? hla)).ne
  have pp := proper j (neq k) (clean k)
  have sub : ∀ x∈r i, ∀ y∈r j, x=y → x=a ∨ x=b := by
    intro x hx y hy h
    subst y
    by_cases ha : x=a
    · exact .inl ha
    by_cases hb : x=b
    · exact .inr hb
    · exact False.elim (proper_has_no_third _ _ a b x ta.1 ta.2 hx
        ua.1 ua.2 hy ab (Ne.symm ha) (Ne.symm hb) pp)
  have e1 := sub c tc.1 c uc.1 rfl
  have e2 := sub d tc.2 d uc.2 rfl
  have sides : samePhysicalSide r (⟨i,k⟩ : Slot r) ⟨i,l⟩ := by
    refine ⟨a,b,hka,?_⟩
    rcases e1 with rfl|rfl <;> rcases e2 with rfl|rfl
    · exact False.elim (cd rfl)
    · exact .inl hla
    · exact .inr hla
    · exact False.elim (cd rfl)
  have e := one_pent_occurrence r (s:=⟨i,k⟩) (t:=⟨i,l⟩) pent simple rfl sides
  exact Fin.ext (congrArg (fun t : Slot r => t.2.val) e).symm

#print axioms clean_pent_mates_distinct
end ChartGates
