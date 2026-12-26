import URMCutAlign

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits URMTreewidth Numbering
variable {V : Type} [LinearOrder V] [Fintype V] {t n m k j : ℕ} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {l r : NiceTD V} {f : V → Fin (t+1)}
    {x : Row (t+1) n m} {y : Row (t+1) k j} {ρ σ : V → ℚ} {φ ψ : ℚ ↪o ℚ}

/-- A single aligned code determines both the verdict and the rational
interpretation of every surviving rank in the canonical parent. -/
theorem join_step (h : (NiceTD.join l r).SubtreeValid G t)
    (L : Ready M l f x) (R : Ready M r f y)
    (left : Rep M l f x ρ φ) (right : Rep M r f y ρ ψ)
    (c : ↥(RowJoin.orders x y)) (θ : ℚ ↪o ℚ)
    (a : ∀ i : Pins x.1 (Fin m), scale φ (x.2.2.2.2 (token x.1 i)).val =
      scale θ (c.val (expose x.1 Sum.inl i)).val)
    (d : ∀ i : Pins x.1 (Fin j), scale ψ (y.2.2.2.2 (token x.1 i)).val =
      scale θ (c.val (expose x.1 Sum.inr i)).val) :
    ((RowJoin.combine x y c).isSome = true ↔ Safe (original M ρ (.join l r))) ∧
    ∀ z, RowJoin.combine x y c = some z →
      ∃ η, Rep M (.join l r) f (canonical z.2.2.1) ρ η ∧
        readRanks (canonical z.2.2.1) η = (RowJoin.remaining x y c).image (scale θ) := by
  let s := slots M l f
  let port := fun v : ↥(Graph.boundary M l) => v.val
  have same : Graph.boundary M l = Graph.boundary M r := by rw [Graph.boundary,Graph.boundary,h.1]
  have cover (i) (hi : y.1 i = true) : ∃ v, s v = i := by
    obtain ⟨v,hv⟩ := R.cover i hi
    exact ⟨⟨v.val,same.symm ▸ v.property⟩,hv⟩
  have gl := glue_join s x y c θ R.clean cover
  have ew : (fun i : Fin m => toLex (θ ((c.val (.inr (.inl i))).val : ℚ),!x.2.2.2.1 i)) =
      scaled φ ∘ segment x := by
    funext i
    exact congrArg (fun v : ℚ => toLex (v,!x.2.2.2.1 i)) (a (.inr i)).symm
  have eu : (fun i : Fin j => toLex (θ ((c.val (.inr (.inr i))).val : ℚ),!y.2.2.2.1 i)) =
      scaled ψ ∘ segment y := by
    funext i
    exact congrArg (fun v : ℚ => toLex (v,!y.2.2.2.1 i)) (d (.inr i)).symm
  rw [ew,eu] at gl
  have view : cuts (rowNet y ψ) (side s k) = cuts (original M ρ r) port := by
    apply (cuts_eq ..).mpr
    intro w u v
    exact right.paths w (u := u.val) (v := v.val) (same ▸ u.property) (same ▸ v.property)
  obtain ⟨ok,eq⟩ := substitute gl (glue_original M ρ h)
    (forest_safe _ L.clean.forest) (forest_safe _ R.clean.forest)
    left.safe right.safe left.view view
  have test : (RowJoin.combine x y c).isSome = true ↔ Safe (original M ρ (.join l r)) := by
    change (RowJoin.scanSlots x.1 (unionCover (Summary.Bits.decode x) (Summary.Bits.decode y)) (RowJoin.rank x y c)
      (RowJoin.weights x y c) (RowJoin.ends x y) (RowJoin.terminals n k x.1)).isSome = true ↔ _
    rw [RowJoin.scanSlots_iff]
    exact (verdict _ _ θ).symm.trans ok
  refine ⟨test,?_⟩
  intro z hz
  have safe := test.mp (by rw [hz] <;> rfl)
  have shown := scan_shows θ s x.1 (unionCover (Summary.Bits.decode x) (Summary.Bits.decode y)) (RowJoin.rank x y c)
    (RowJoin.weights x y c) (RowJoin.ends x y) (RowJoin.terminals n k x.1) L.hit hz
  have pin : (fun v => scale θ (RowJoin.rank x y c (common s n k v))) = fun v => ρ v.val := by
    funext v
    rw [common,RowJoin.rank_pin x y c _ (L.hit v)]
    exact (a (.inl ⟨_,L.hit v⟩)).symm.trans (left.ranks v.val v.property)
  rw [pin,eq] at shown
  have origin : (RowJoin.remaining x y c).image (scale θ) ⊆
      (Graph.ground M (.join l r)).image ρ := by
    refine Subset.trans (image_subset_image (RowJoin.projection x y c hz).subset) ?_
    have mask : x.1 = y.1 := funext fun i => ((mem_filter.mp c.property).2.1 i).2.1.symm
    rw [image_union,RowJoin.leftValues,RowJoin.rightValues,
      code_values x _ rfl Sum.inl c.val φ θ a,code_values y _ mask Sum.inr c.val ψ θ d]
    apply union_subset
    · refine Subset.trans left.origin (image_subset_image ?_)
      exact fun _ hv => mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩
    · refine Subset.trans right.origin (image_subset_image ?_)
      exact fun _ hv => mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩
  refine from_shows (td := .join l r) (f := f) (z := z) safe ?_ origin shown
  intro u v he hm
  exact (mem_union.mp he).elim (fun m => left.paired u v m hm) (fun m => right.paired u v m hm)

theorem Realized.join (h : (NiceTD.join l r).SubtreeValid G t)
    (fit : Program.InjectiveOnBag l.bag f) (L : Ready M l f x) (R : Ready M r f y)
    (left : Realized M l f x) (right : Realized M r f y)
    (c : ↥(RowJoin.orders x y)) {z} (hz : RowJoin.combine x y c = some z) :
    Realized M (.join l r) f (canonical z.2.2.1) := by
  obtain ⟨_,ok,_,hl,hr⟩ := mem_filter.mp c.property
  have fit' : Program.InjectiveOnBag r.bag f := by rw [← h.1]; exact fit
  obtain ⟨u,α,A,a⟩ := left.on_code fit x.1 rfl Sum.inl c.val hl
  obtain ⟨v,β,D,d⟩ := right.on_code fit' x.1 (funext fun i => (ok i).2.1.symm) Sum.inr c.val hr
  let ρ := fun z => if z ∈ Graph.ground M l then u z else v z
  have la : Rep M l f x ρ α := A.replace h.2.2.2.1 (fun _ h => if_pos h)
  have rb : Rep M r f y ρ β := by
    apply D.replace h.2.2.2.2
    intro z hz
    by_cases here : z ∈ Graph.ground M l
    · have bag := h.2.1 (mem_inter.mpr ⟨(mem_inter.mp here).1,(mem_inter.mp hz).1⟩)
      have sat := (mem_inter.mp hz).2
      have bit := (L.active z bag).mpr sat
      have agree : scale α (vertexRank x (f z)) = scale β (vertexRank y (f z)) :=
        (a (.inl ⟨f z,bit⟩)).trans (d (.inl ⟨f z,bit⟩)).symm
      exact (if_pos here : ρ z = u z).trans
        ((A.ranks z (mem_inter.mpr ⟨bag,sat⟩)).symm.trans
          (agree.trans (D.ranks z (mem_inter.mpr ⟨h.1 ▸ bag,sat⟩))))
    · exact if_neg here
  obtain ⟨η,rep,_⟩ := (join_step h L R la rb c unitScale a d).2 z hz
  exact ⟨ρ,η,rep⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.join_step
#print axioms URMForestLift.Reduction.Cut.Realized.join
