import URMIncVertices

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}

theorem linked_join (h : (NiceTD.join l r).SubtreeValid G t)
    (fit : InjectiveOnBag l.bag f) (ready : Cut.Ready M l f p.state.2.2)
    (a : Named M ρ l f p.state.2.2) (d : Named M ρ r f q.state.2.2)
    (left : Lineage G t M w ρ l f p a.src.g.edges)
    (right : Lineage G t M w ρ r f q d.src.g.edges)
    (c : ↥(RowJoin.orders p.state.2.2 q.state.2.2)) (η : ℚ ↪o ℚ)
    (lp : FitsCode p.state.2.2 a.scale p.state.2.2.1 Sum.inl c.val η)
    (rp : FitsCode q.state.2.2 d.scale p.state.2.2.1 Sum.inr c.val η)
    {z : Output.Entry (t+1)} (pass : RowJoin.combine p.state.2.2 q.state.2.2 c = some z)
    (after : Cut.Ready M (.join l r) f (canonical z.2.2.1)) :
    Linked G M w ρ (.join l r) f (Bundle.combine p q c z) := by
  let x := p.state.2.2
  let y := q.state.2.2
  have ls (i) : (data M ρ).weight (a.names.name i).val =
      toLex (η ((c.val (.inr (.inl i))).val : ℚ),!x.2.2.2.1 i) :=
    (a.weights i).trans (congrArg (fun v : ℚ => toLex (v,!x.2.2.2.1 i)) (lp (.inr i)))
  have rs (i) : (data M ρ).weight (d.names.name i).val =
      toLex (η ((c.val (.inr (.inr i))).val : ℚ),!y.2.2.2.1 i) :=
    (d.weights i).trans (congrArg (fun v : ℚ => toLex (v,!y.2.2.2.1 i)) (rp (.inr i)))
  obtain ⟨bits,s,copy,pl,pr,out⟩ :=
    join_incidence h a.src d.src fit x y c a.names d.names η ls rs ready pass
  have rank (i) (hi : i ∈ boundary M (.join l r)) :
      Cut.scale η (RowJoin.rank x y c (RowJoin.embed (t+1) p.state.1 q.state.1 (.inl (f i)))) =
        ρ i := by
    have bit : x.1 (f i) = true := ready.hit ⟨i,hi⟩
    rw [RowJoin.rank_pin x y c _ bit]
    exact (lp (.inl ⟨f i,bit⟩)).symm.trans (a.ranks i hi)
  have pair (i j) (he : s(i,j) ∈ (NiceTD.join l r).introEdges) (hm : s(i,j) ∈ M) : ρ i = ρ j :=
    (mem_union.mp he).elim (fun e => a.paired i j e hm) (fun e => d.paired i j e hm)
  obtain ⟨b,mem⟩ := named_output (p := Bundle.combine p q c z) rfl out after rank pair
  exact ⟨b,.join a d left right h c η lp rp pass bits copy
    (fun i hi => (mem i).trans (pl i hi)) (fun i hi => (mem i).trans (pr i hi))⟩

/-- Move an existing child decoding onto a chosen branch code. Only
the exposed pins constrain the embedding. It also acts on hidden ranks. -/
theorem fit_pins {b n m : ℕ} {I : Type} [Fintype I]
    (x : Row b n m) (φ : ℚ ↪o ℚ) (mask : Fin b → Bool) (eq : mask = x.1)
    (j : Fin m → I) (c : Code (Pins mask I)) (ok : Respects mask (Summary.Bits.decode x) j c) :
    ∃ θ : ℚ ↪o ℚ, FitsCode x (φ.trans θ) mask j c Cut.unitScale := by
  subst mask
  let u := fun i : Pins x.1 (Fin m) => Cut.scale φ (x.2.2.2.2 (token x.1 i)).val
  let v := fun i : Pins x.1 (Fin m) => ((c (expose x.1 j i)).val : ℚ)
  have cmp (i k) : u i ≤ u k ↔ v i ≤ v k := by
    simp only [u,v,Cut.scale,φ.le_iff_le,Nat.cast_le]
    change x.2.2.2.2 (token x.1 i) ≤ x.2.2.2.2 (token x.1 k) ↔
      c (expose x.1 j i) ≤ c (expose x.1 j k)
    rw [← pin_le,← ok i k,decide_eq_true_eq]
  obtain ⟨θ,pin⟩ := Piece.align u v cmp
  exact ⟨θ,pin⟩

theorem merge_linked (h : (NiceTD.join l r).SubtreeValid G t)
    (fit : InjectiveOnBag l.bag f) (ready : Cut.Ready M l f p.state.2.2)
    (A : Linked G M w ρ l f p) (D : Linked G M w σ r f q)
    (c : ↥(RowJoin.orders p.state.2.2 q.state.2.2))
    {z : Output.Entry (t+1)} (pass : RowJoin.combine p.state.2.2 q.state.2.2 c = some z)
    (after : Cut.Ready M (.join l r) f (canonical z.2.2.1)) :
    ∃ τ, Linked G M w τ (.join l r) f (Bundle.combine p q c z) := by
  obtain ⟨a,left⟩ := A
  obtain ⟨d,right⟩ := D
  obtain ⟨ok,_,hl,hr⟩ := RowJoin.order_spec p.state.2.2 q.state.2.2 c
  obtain ⟨α,lp⟩ := fit_pins p.state.2.2 a.scale _ rfl Sum.inl c.val hl
  obtain ⟨β,rp⟩ := fit_pins q.state.2.2 d.scale p.state.2.2.1
    (funext fun i => (ok i).2.1.symm) Sum.inr c.val hr
  let τ := fun i => if i ∈ ground M l then α (ρ i) else β (σ i)
  have L (i) (hi : i ∈ ground M l) : α (ρ i) = τ i := (if_pos hi).symm
  have R (i) (hi : i ∈ ground M r) : β (σ i) = τ i := by
    by_cases here : i ∈ ground M l
    · have bag := h.2.1 (mem_inter.mpr ⟨(mem_inter.mp here).1,(mem_inter.mp hi).1⟩)
      have sat := (mem_inter.mp hi).2
      have bit := (ready.active i bag).mpr sat
      have same : Cut.scale (d.scale.trans β) (vertexRank q.state.2.2 (f i)) =
          Cut.scale (a.scale.trans α) (vertexRank p.state.2.2 (f i)) :=
        (rp (.inl ⟨f i,bit⟩)).trans (lp (.inl ⟨f i,bit⟩)).symm
      exact (congrArg β (d.ranks i (mem_inter.mpr ⟨h.1 ▸ bag,sat⟩))).symm.trans
        (same.trans ((congrArg α (a.ranks i (mem_inter.mpr ⟨bag,sat⟩))).trans (L i here)))
    · exact (if_neg here).symm
  exact ⟨τ,linked_join h fit ready (a.rebase h.2.2.2.1 α L) (d.rebase h.2.2.2.2 β R)
    (left.rebase h.2.2.2.1 α L) (right.rebase h.2.2.2.2 β R) c Cut.unitScale lp rp pass after⟩

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.linked_join
#print axioms URMForestLift.Reduction.Graph.fit_pins
#print axioms URMForestLift.Reduction.Graph.merge_linked
