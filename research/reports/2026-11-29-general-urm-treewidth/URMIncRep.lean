import URMIncProgram

namespace URMForestLift.Reduction.Graph
open Finset Summary.Bits Summary.Bits.Program Numbering URMTreewidth
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V] [LinearOrder (Sym2 V)]
    {G : SimpleGraph V} {t : ℕ} {td l r : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {ρ σ : V → ℚ} {u v : V}
    {w : Sym2 V → ℤ} {p q : Bundle (t+1)}
variable {n m : ℕ} {x : Row (t+1) n m}

theorem Named.source_cuts (a : Named M ρ td f x) (fit : InjectiveOnBag td.bag f) :
    Cut.cuts (Cut.rowNet x a.scale) (Cut.side (Cut.slots M td f) n) =
      Cut.cuts (Cut.treeNet a.src.reduced.tree (data M ρ).weight)
        (fun i : ↥(boundary M td) => i.val) := by
  let r := a.src.reduced.tree
  let read := inRow (boundary M td) f (fun i => (a.names.priv i).val)
  let k : V → V ⊕ Vertex (t+1) n := Sum.inl
  let P := fun i => (r.ends i).map k k
  let middle : Cut.Net (Sym2 V) (V ⊕ Vertex (t+1) n) :=
    ⟨P,(data M ρ).weight,fun i => i ∈ r.edges⟩
  let port := fun i : ↥(boundary M td) => k i.val
  have bag : InjectiveOnBag (boundary M td) f :=
    fun u hu v hv => fit u (mem_inter.mp hu).1 v (mem_inter.mp hv).1
  have hit (i : ↥(boundary M td)) :
      padded read (Cut.side (Cut.slots M td f) n i) = port i := by
    have eq : read (Cut.side (Cut.slots M td f) n i) = some i.val :=
      (fromBag_iff bag _ _).mpr ⟨i.property,rfl⟩
    simp only [padded,eq,Option.elim] <;> rfl
  apply Eq.trans (b := Cut.cuts middle port)
  · refine Cut.rename_cuts _ _ _ _ (padded read) (fun i => (a.names.name i).val)
      (padded_inj (a.names.partial_injection fit)) hit
      (fun i _ => (a.names.name i).property) ?_ ?_ a.weights
    · intro j hj
      obtain ⟨i,e⟩ := a.names.name.surjective ⟨j,hj⟩
      exact ⟨i,trivial,congrArg Subtype.val e⟩
    · intro i
      exact padded_pair (f := read) (x.2.2.1 i) (r.ends (a.names.name i).val) (a.names.incidence i)
  · symm
    exact Cut.rename_cuts _ _ _ _ k id (fun _ _ e => Sum.inl.inj e) (fun _ => rfl)
      (fun _ h => h) (fun j hj => ⟨j,hj,rfl⟩) (fun _ => .inl rfl) (fun _ => rfl)

/-- A decoded segment carries the minimum rank of an actual occurrence,
even if neither of the original endpoints remains in the compressed tree. -/
theorem Named.origin (a : Named M ρ td f x) (h : td.SubtreeValid G t)
    (ready : Cut.Ready M td f x) : Cut.readRanks x a.scale ⊆ (ground M td).image ρ := by
  rw [Cut.readRanks_eq]
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  cases i with
  | inl i =>
    obtain ⟨v,e⟩ := ready.cover i.val i.property
    have hit : v.val ∈ ground M td := mem_inter.mpr
      ⟨NiceTD.bag_subset_allVerts td (mem_inter.mp v.property).1,(mem_inter.mp v.property).2⟩
    refine mem_image.mpr ⟨_,hit,?_⟩
    change ρ v.val = Cut.scale a.scale (vertexRank x i.val)
    rw [← e]
    exact (a.ranks v.val v.property).symm
  | inr i =>
    let e := (a.names.name i).val
    have mem : e ∈ inputsAt M td :=
      a.src.reduced.trace.names_inside a.src.run (a.names.name i).property
    obtain ⟨l,r⟩ := inputs_inside h e mem
    have rank : min (ρ (ends e).1) (ρ (ends e).2) =
        Cut.scale a.scale (x.2.2.2.2 (.inr i)).val :=
      congrArg (fun s : ℚ ×ₗ Bool => (ofLex s).1) (a.weights i)
    rcases le_total (ρ (ends e).1) (ρ (ends e).2) with le|le
    · exact mem_image.mpr ⟨_,l,(min_eq_left le).symm.trans rank⟩
    · exact mem_image.mpr ⟨_,r,(min_eq_right le).symm.trans rank⟩

theorem Named.rep (a : Named M ρ td f x) (h : td.SubtreeValid G t)
    (fit : InjectiveOnBag td.bag f) (ready : Cut.Ready M td f x) :
    Cut.Rep M td f x ρ a.scale := by
  let p := fun i : ↥(boundary M td) => i.val
  have run := a.src.run
  rw [a.src.pairs] at run
  have eq := (Cut.run_cuts (g := a.src.g) a.src.run p).trans
    (Cut.trace_cuts a.src.reduced.trace p (fun i => i.property))
  rw [a.src.pairs] at eq
  exact ⟨(Cut.original_safe M ρ td run).mpr a.src.safe,a.paired,a.ranks,
    (a.source_cuts fit).trans eq.symm,a.origin h ready⟩

end
end URMForestLift.Reduction.Graph
#print axioms URMForestLift.Reduction.Graph.Named.source_cuts
#print axioms URMForestLift.Reduction.Graph.Named.origin
#print axioms URMForestLift.Reduction.Graph.Named.rep
