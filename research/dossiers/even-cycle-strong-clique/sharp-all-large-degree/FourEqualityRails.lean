import PathFourEquality

namespace StrongCliqueWeighted.PathDensity
variable {V : Type*} [DecidableEq V] [Fintype V]
open scoped BigOperators

/-- The residual K₄ parts can be distributed across four disjoint paths.
The recurrence uses equality itself to extract the next part. -/
theorem four_equality_rails (B : SimpleGraph V) [DecidableRel B.Adj]
    (I : Finset V)
    (hno : ∀ l, InSetPath B.Adj I l → l.length ≤ 4) :
    ∀ (S : Finset V), S ⊆ I →
      2*(insideEdges B.edgeFinset S).card = S.card*3 →
      ∀ (a b : Fin 4 → V),
      (∀ i, a i ∉ S ∧ b i ∉ S) →
      (∀ i, Bᶜ.Adj (a i) (b i)) →
      (∀ i x, x ∈ S → Bᶜ.Adj (a i) x ∧ Bᶜ.Adj x (b i)) →
      ∃ L : Fin 4 → List V,
        (∀ i, (a i :: (L i ++ [b i])).IsChain Bᶜ.Adj) ∧
        (∀ i, (L i).Nodup ∧ ∀ x ∈ L i, x ∈ S) ∧
        (∀ i j, i ≠ j → ∀ x ∈ L i, x ∉ L j) ∧
        (∑ i : Fin 4, (L i).length) = S.card := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hSI heq a b hab hred hcontact
    by_cases hs : S.Nonempty
    · obtain ⟨C,hCS,hC4,hcl,hiso,hT⟩ := path_four_equality_split B S hs
        (fun l hl ↦ hno l ⟨hl.1,hl.2.1,fun z hz ↦ hSI (hl.2.2 z hz)⟩) heq
      let T := S \ C
      have hTS : T ⊂ S := Finset.sdiff_ssubset hCS
        (Finset.card_pos.mp (by omega))
      have hTC : T.card = S.card-C.card := Finset.card_sdiff_of_subset hCS
      let e : {x : V // x ∈ C} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hC4)
      let c : Fin 4 → V := fun i ↦ (e.symm i).val
      have hc (i : Fin 4) : c i ∈ C := (e.symm i).property
      have hci : Function.Injective c := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
      obtain ⟨L,hL,hLN,hLD,hLL⟩ :=
        ih T hTS (hTS.le.trans hSI) hT c b
          (by
            intro i
            exact ⟨fun hx ↦ (Finset.mem_sdiff.mp hx).2 (hc i),
              fun h ↦ (hab i).2 (hTS.le h)⟩)
          (fun i ↦ (hcontact i (c i) (hCS (hc i))).2)
          (by
            intro i x hx
            have hbx := (hcontact i x (hTS.le hx)).2
            refine ⟨SimpleGraph.compl_adj B _ _ |>.mpr ⟨?_,?_⟩,hbx⟩
            · intro hh
              exact (Finset.mem_sdiff.mp hx).2 (hh ▸ hc i)
            · intro hh
              exact (Finset.mem_sdiff.mp hx).2 (hiso (c i) (hc i) x (hTS.le hx) hh))
      refine ⟨fun i ↦ c i :: L i,?_,?_,?_,?_⟩
      · intro i
        exact List.isChain_cons_cons.mpr ⟨(hcontact i (c i) (hCS (hc i))).1,hL i⟩
      · intro i
        refine ⟨List.nodup_cons.mpr ⟨fun hx ↦
          (Finset.mem_sdiff.mp ((hLN i).2 _ hx)).2 (hc i),(hLN i).1⟩,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hCS (hc i)
        · exact hTS.le ((hLN i).2 _ hx)
      · intro i j hij x hx hy
        rcases List.mem_cons.mp hx with rfl|hx <;> rcases List.mem_cons.mp hy with hr|hy
        · exact hij (hci hr)
        · exact (Finset.mem_sdiff.mp ((hLN j).2 _ hy)).2 (hc i)
        · exact (Finset.mem_sdiff.mp ((hLN i).2 _ hx)).2 (hr.symm ▸ hc j)
        · exact hLD i j hij x hx hy
      · change (∑ i : Fin 4, ((L i).length+1)) = S.card
        rw [Finset.sum_add_distrib,hLL,show (∑ _ : Fin 4, (1:ℕ)) = 4 by decide]
        rw [hTC,hC4]
        have hle := Finset.card_le_card hCS
        rw [hC4] at hle
        omega
    · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst S
      refine ⟨fun _ ↦ [],?_,by simp,by simp,by simp⟩
      intro i
      simpa using hred i

#print axioms four_equality_rails
end StrongCliqueWeighted.PathDensity
