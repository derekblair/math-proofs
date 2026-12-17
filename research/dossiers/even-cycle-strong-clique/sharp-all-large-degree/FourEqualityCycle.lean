import FourRailsNodup

namespace StrongCliqueWeighted
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

private def fourSlotCode (p : Fin 4 × Bool) : Bool × Fin 4 :=
  (p.1.val % 2 == 1, ⟨2*(p.1.val/2)+(if p.2 then 1 else 0),by
    have h := p.1.isLt
    cases p.2 <;> simp <;> omega⟩)

private theorem fourSlotCode_inj : Function.Injective fourSlotCode := by decide
private theorem fourSlotCode_step (i : Fin 4) :
    (fourSlotCode (i,true)).1 ≠ (fourSlotCode (i+1,false)).1 := by fin_cases i <;> decide

/-- At P5-free equality, any core of more than four vertices has an
ordinary cyclic order with exactly four missing edges in its complement. -/
theorem four_equality_cycle (B : SimpleGraph V) [DecidableRel B.Adj]
    (I : Finset V) (hI : 4 < I.card)
    (hno : ∀ l, PathDensity.InSetPath B.Adj I l → l.length ≤ 4)
    (heq : 2*(insideEdges B.edgeFinset I).card = I.card*3) :
    ∃ L : List V, L.Nodup ∧ (∀ x ∈ L, x ∈ I) ∧ L.length = I.card ∧
      (∀ (D : DecidableRel Bᶜ.Adj),
        cycleWeight (fun a b ↦ @ite ℕ (Bᶜ.Adj a b) (D a b) 1 2) L = I.card+4) := by
  classical
  obtain ⟨C0,hC0,h04,h0cl,h0iso,h0eq⟩ := PathDensity.path_four_equality_split B I
    (Finset.card_pos.mp (by omega)) hno heq
  let T := I \ C0
  have hTi : T ⊆ I := Finset.sdiff_subset
  have hTC : T.card = I.card-C0.card := Finset.card_sdiff_of_subset hC0
  obtain ⟨C1,hC1,h14,h1cl,h1iso,h1eq⟩ := PathDensity.path_four_equality_split B T
    (Finset.card_pos.mp (by omega))
    (fun l hl ↦ hno l ⟨hl.1,hl.2.1,fun x hx ↦ hTi (hl.2.2 x hx)⟩) h0eq
  let S := T \ C1
  have hST : S ⊆ T := Finset.sdiff_subset
  have hSC : S.card = T.card-C1.card := Finset.card_sdiff_of_subset hC1
  let e0 : {x : V // x ∈ C0} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using h04)
  let e1 : {x : V // x ∈ C1} ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using h14)
  let z : Bool × Fin 4 → V := fun p ↦
    if p.1 then (e1.symm p.2).val else (e0.symm p.2).val
  have hz0 (i : Fin 4) : z (false,i) ∈ C0 := (e0.symm i).property
  have hz1 (i : Fin 4) : z (true,i) ∈ C1 := (e1.symm i).property
  have hzs (i : Bool × Fin 4) : z i ∈ I := by
    obtain ⟨a,j⟩ := i
    cases a
    · exact hC0 (hz0 j)
    · exact hTi (hC1 (hz1 j))
  have hn0 (i : Fin 4) : z (false,i) ∉ T := fun h ↦ (Finset.mem_sdiff.mp h).2 (hz0 i)
  have hn1 (i : Fin 4) : z (true,i) ∉ S := fun h ↦ (Finset.mem_sdiff.mp h).2 (hz1 i)
  have hzinj : Function.Injective z := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    cases a <;> cases b
    · have h₀ : i = j := e0.symm.injective (Subtype.ext h)
      simp [h₀]
    · exact (hn0 i (h.symm ▸ hC1 (hz1 j))).elim
    · exact (hn0 j (h ▸ hC1 (hz1 i))).elim
    · have h₁ : i = j := e1.symm.injective (Subtype.ext h)
      simp [h₁]
  have hcross01 (i j : Fin 4) : Bᶜ.Adj (z (false,i)) (z (true,j)) := by
    apply (SimpleGraph.compl_adj B _ _).mpr
    exact ⟨fun h ↦ hn0 i (h.symm ▸ hC1 (hz1 j)),
      fun h ↦ (Finset.mem_sdiff.mp (hC1 (hz1 j))).2
        (h0iso _ (hz0 i) _ (hTi (hC1 (hz1 j))) h)⟩
  have hcross (p q : Bool × Fin 4) (hpq : p.1 ≠ q.1) : Bᶜ.Adj (z p) (z q) := by
    obtain ⟨a,i⟩ := p
    obtain ⟨b,j⟩ := q
    cases a <;> cases b
    · exact (hpq rfl).elim
    · exact hcross01 i j
    · exact (hcross01 j i).symm
    · exact (hpq rfl).elim
  have hzN (p : Bool × Fin 4) : z p ∉ S := by
    obtain ⟨a,j⟩ := p
    cases a
    · exact fun h ↦ hn0 j (hST h)
    · exact hn1 j
  have hzA (p : Bool × Fin 4) (x : V) (hx : x ∈ S) : Bᶜ.Adj (z p) x := by
    apply (SimpleGraph.compl_adj B _ _).mpr
    refine ⟨fun h ↦ hzN p (h.symm ▸ hx),?_⟩
    intro h
    obtain ⟨a,j⟩ := p
    cases a
    · exact (Finset.mem_sdiff.mp (hST hx)).2 (h0iso _ (hz0 j) _ (hTi (hST hx)) h)
    · exact (Finset.mem_sdiff.mp hx).2 (h1iso _ (hz1 j) _ (hST hx) h)
  let u : Fin 4 → V := fun i ↦ z (fourSlotCode (i,false))
  let v : Fin 4 → V := fun i ↦ z (fourSlotCode (i,true))
  have hu (i : Fin 4) : u i ∈ I := hzs _
  have hv (i : Fin 4) : v i ∈ I := hzs _
  have hdoub (i : Fin 4) : B.Adj (u i) (v i) := by
    fin_cases i
    · apply h0cl _ (hz0 0) _ (hz0 1)
      exact fun h ↦ (by decide : (false,(0:Fin 4)) ≠ (false,1)) (hzinj h)
    · apply h1cl _ (hz1 0) _ (hz1 1)
      exact fun h ↦ (by decide : (true,(0:Fin 4)) ≠ (true,1)) (hzinj h)
    · apply h0cl _ (hz0 2) _ (hz0 3)
      exact fun h ↦ (by decide : (false,(2:Fin 4)) ≠ (false,3)) (hzinj h)
    · apply h1cl _ (hz1 2) _ (hz1 3)
      exact fun h ↦ (by decide : (true,(2:Fin 4)) ≠ (true,3)) (hzinj h)
  obtain ⟨R,hR,hRN,hRD,hRL⟩ := PathDensity.four_equality_rails B I hno S (hST.trans hTi)
    h1eq v (fun i ↦ u (i+1)) (fun i ↦ ⟨hzN _,hzN _⟩)
    (fun i ↦ hcross _ _ (fourSlotCode_step i))
    (fun i x hx ↦ ⟨hzA _ x hx,(hzA _ x hx).symm⟩)
  let L := (u 0 :: v 0 :: R 0) ++ (u 1 :: v 1 :: R 1) ++
    (u 2 :: v 2 :: R 2) ++ (u 3 :: v 3 :: R 3)
  have hL : L.length = I.card := by
    have hh := hRL
    rw [Fin.sum_univ_four,hSC,hTC,h04,h14] at hh
    have hI8 := Finset.card_le_card hC1
    rw [h14,hTC,h04] at hI8
    simp only [L,List.length_append,List.length_cons]
    omega
  refine ⟨L,four_rails_order_nodup u v R ?_ (fun i ↦ (hRN i).1) hRD ?_,?_,hL,?_⟩
  · intro p q hpq
    apply fourSlotCode_inj
    apply hzinj
    obtain ⟨i,a⟩ := p
    obtain ⟨j,b⟩ := q
    cases a <;> cases b <;> exact hpq
  · intro i j
    exact ⟨fun h ↦ hzN _ ((hRN j).2 _ h),fun h ↦ hzN _ ((hRN j).2 _ h)⟩
  · intro x hx
    simp only [L,List.append_assoc,List.mem_append,List.mem_cons] at hx
    rcases hx with (rfl|rfl|hx)|(rfl|rfl|hx)|(rfl|rfl|hx)|(rfl|rfl|hx)
    all_goals first | exact hu _ | exact hv _ | exact hTi (hST ((hRN _).2 _ hx))
  · intro D
    have hw := four_rails_exact_weight
      (fun a b ↦ @ite ℕ (Bᶜ.Adj a b) (D a b) 1 2) u v R
      (fun i ↦ if_neg (fun he ↦ ((SimpleGraph.compl_adj B _ _).mp he).2 (hdoub i)))
      (fun i ↦ (hR i).imp (fun _ _ he ↦ if_pos he))
    change cycleWeight _ L = L.length+4 at hw
    rw [hL] at hw
    exact hw

#print axioms four_equality_cycle
end StrongCliqueWeighted
