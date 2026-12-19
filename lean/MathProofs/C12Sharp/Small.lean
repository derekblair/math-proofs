import MathProofs.C12Sharp.SmallWitnesses

/-! The radius-two count from C8Profile.smallUpper, stated directly for
an unordered edge set. No excluded-cycle hypothesis is needed here. -/
namespace C12Sharp.Small
open SimpleGraph Finset

theorem ball_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} {d : ℕ} (sub : F ⊆ G.edgeFinset)
    (strong : Strong G F) (cap : ∀ v, G.degree v ≤ d) :
    F.card ≤ (d - 1) * d + (d - 1) * d + min d 1 := by
  classical
  by_cases empty : F = ∅
  · simp [empty]
  obtain ⟨edge,he⟩ := nonempty_iff_ne_empty.mpr empty
  induction edge using Sym2.inductionOn with
  | _ x y =>
    have xy := G.mem_edgeSet.mp (mem_edgeFinset.mp (sub he))
    let side (a b : V) := ((G.neighborFinset a).erase b).biUnion (fun v => G.incidenceFinset v)
    have budget (a b : V) (ab : G.Adj a b) : (side a b).card ≤ (d-1)*d := by
      apply (card_biUnion_le_card_mul _ _ d (fun i _ => (G.card_incidenceFinset_eq_degree i).trans_le
        (cap i))).trans
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ab), card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (cap a) 1)
    have covers : F ⊆ insert s(x,y) (side x y ∪ side y x) := by
      intro f
      induction f using Sym2.inductionOn with
      | _ u v =>
        intro hf
        have uv := G.mem_edgeSet.mp (mem_edgeFinset.mp (sub hf))
        have hit (a b : V) (h : (G.Adj a u ∧ b ≠ u) ∨ (G.Adj a v ∧ b ≠ v)) :
            s(u,v) ∈ side a b := by
          apply mem_biUnion.mpr
          rcases h with ⟨h,n⟩ | ⟨h,n⟩
          · exact ⟨u,mem_erase.mpr ⟨n.symm,(G.mem_neighborFinset _ _).mpr h⟩,
              mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_left_iff.mpr uv)⟩
          · exact ⟨v,mem_erase.mpr ⟨n.symm,(G.mem_neighborFinset _ _).mpr h⟩,
              mem_incidenceFinset.mpr (G.mk'_mem_incidenceSet_right_iff.mpr uv)⟩
        rw [mem_insert,mem_union,Sym2.eq_iff]
        by_cases xu : x = u
        · by_cases yv : y = v
          · exact .inl (.inl ⟨xu.symm,yv.symm⟩)
          · exact .inr (.inl (hit x y (.inr ⟨xu.symm ▸ uv,yv⟩)))
        by_cases xv : x = v
        · by_cases yu : y = u
          · exact .inl (.inr ⟨yu.symm,xv.symm⟩)
          · exact .inr (.inl (hit x y (.inl ⟨xv.symm ▸ uv.symm,yu⟩)))
        by_cases yu : y = u
        · exact .inr (.inr (hit y x (.inr ⟨yu.symm ▸ uv,xv⟩)))
        by_cases yv : y = v
        · exact .inr (.inr (hit y x (.inl ⟨yv.symm ▸ uv.symm,xu⟩)))
        rcases strong he hf with h|h|h|h|h|h|h|h
        · contradiction
        · contradiction
        · contradiction
        · contradiction
        · exact .inr (.inl (hit x y (.inl ⟨h,yu⟩)))
        · exact .inr (.inl (hit x y (.inr ⟨h,yv⟩)))
        · exact .inr (.inr (hit y x (.inl ⟨h,xu⟩)))
        · exact .inr (.inr (hit y x (.inr ⟨h,xv⟩)))
    have pos := xy.degree_pos_left.trans_le (cap x)
    refine (card_le_card covers).trans ((card_insert_le _ _).trans ?_)
    have hu := card_union_le (side x y) (side y x)
    have bx := budget x y xy
    have by' := budget y x xy.symm
    refine (Nat.add_le_add_right (hu.trans (Nat.add_le_add bx by')) 1).trans ?_
    omega

private theorem upper {m d : ℕ} (h : m ∈ sizes d) :
    m ≤ (d - 1) * d + (d - 1) * d + min d 1 := by
  obtain ⟨_,_,_,_,_,cap,_,sub,pair,rfl⟩ := h
  exact ball_bound sub pair cap

theorem sharp_zero : IsGreatest (sizes 0) 0 := ⟨cap0, fun _ h => upper h⟩
theorem sharp_one : IsGreatest (sizes 1) 1 := ⟨cap1, fun _ h => upper h⟩
theorem sharp_two : IsGreatest (sizes 2) 5 := ⟨cap2, fun _ h => upper h⟩

end C12Sharp.Small
