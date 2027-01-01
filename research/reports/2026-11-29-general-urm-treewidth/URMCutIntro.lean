import URMCutAlign

namespace URMForestLift.Reduction.Cut
open Finset Summary.Bits URMTreewidth Numbering
variable {I U : Type}

theorem isolated_iff (N : Net I U) (w : Score) (x y : U)
    (off : ∀ i, N.used i → (N.pair i).1 ≠ x ∧ (N.pair i).2 ≠ x) :
    reaches N w x y ↔ x = y := by
  classical
  constructor
  · intro path
    have h := constant_on (fun z => decide (z = x))
      (s := fun i => N.used i ∧ w ≤ N.score i) (p := N.pair)
      (fun i hi => by simp [(off i hi.1).1,(off i hi.1).2]) path
    exact (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm
  · rintro rfl
    exact .refl

variable {V : Type} [LinearOrder V] [Fintype V] {G : SimpleGraph V}
    {t m n : ℕ} {td : NiceTD V} {M : Finset (Sym2 V)}
    {f : V → Fin (t+1)} {x : Row (t+1) n m} {u : V} {ρ : V → ℚ} {φ : ℚ ↪o ℚ}

theorem Rep.add_paths (rep : Rep M td f x ρ φ) (ready : Ready M td f x)
    (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : Program.InjectiveOnBag (insert u td.bag) f) (free : x.1 (f u) = false) :
    let parent := NiceTD.introV u td
    cuts (rowNet x φ) (side (slots M parent f) n) =
      cuts (original M ρ parent) (fun v : ↥(Graph.boundary M parent) => v.val) := by
  intro parent
  apply (cuts_eq ..).mpr
  intro w a b
  have left (i) (_ : (rowNet x φ).used i) :
      ((rowNet x φ).pair i).1 ≠ .inl (f u) ∧ ((rowNet x φ).pair i).2 ≠ .inl (f u) :=
    (ready.clean.unused _ free).2 i
  have right (i) (hi : (original M ρ td).used i) :
      (Graph.ends i).1 ≠ u ∧ (Graph.ends i).2 ≠ u := by
    obtain ⟨l,r⟩ := Graph.inputs_inside (M := M) h.2.2 i hi
    exact ⟨fun eq => h.1 (eq ▸ (mem_inter.mp l).1),fun eq => h.1 (eq ▸ (mem_inter.mp r).1)⟩
  have atNew (v) (hv : v ∈ insert u td.bag) :
      reaches (rowNet x φ) w (.inl (f u)) (.inl (f v)) ↔ reaches (original M ρ td) w u v := by
    rw [isolated_iff (rowNet x φ) w (.inl (f u)) (.inl (f v)) left,
      isolated_iff (original M ρ td) w u v right]
    exact ⟨fun e => fit u (mem_insert_self _ _) v hv (Sum.inl.inj e),
      fun e => by rw [e]⟩
  obtain ⟨ha,sa⟩ := mem_inter.mp a.property
  obtain ⟨hb,sb⟩ := mem_inter.mp b.property
  change reaches (rowNet x φ) w (.inl (f a.val)) (.inl (f b.val)) ↔
    reaches (original M ρ td) w a.val b.val
  rcases mem_insert.mp ha with eq|ha
  · rw [eq]; exact atNew _ hb
  rcases mem_insert.mp hb with eq|hb
  · rw [eq]
    exact ⟨fun p => reversePath ((atNew _ (mem_insert_of_mem ha)).mp (reversePath p)),
      fun p => reversePath ((atNew _ (mem_insert_of_mem ha)).mpr (reversePath p))⟩
  · exact rep.paths w (mem_inter.mpr ⟨ha,sa⟩) (mem_inter.mpr ⟨hb,sb⟩)

theorem intro_ground (M : Finset (Sym2 V)) (u : V) (td : NiceTD V) :
    Graph.ground M td ⊆ Graph.ground M (.introV u td) :=
  fun _ hv => mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hv).1,(mem_inter.mp hv).2⟩

theorem Rep.inactive (rep : Rep M td f x ρ φ) (off : u ∉ satVerts M) :
    Rep M (.introV u td) f x ρ φ := by
  have sub : Graph.boundary M (.introV u td) ⊆ Graph.boundary M td := by
    intro i hi
    obtain ⟨mem,sat⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨(mem_insert.mp mem).resolve_left (fun eq => off (eq ▸ sat)),sat⟩
  refine ⟨rep.safe,rep.paired,fun v hv => rep.ranks v (sub hv),?_,
    Subset.trans rep.origin (image_subset_image (intro_ground M u td))⟩
  apply (cuts_eq ..).mpr
  exact fun w i j => rep.paths w (sub i.property) (sub j.property)

theorem Rep.activate (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : Program.InjectiveOnBag (insert u td.bag) f) (ready : Ready M td f x)
    (rep : Rep M td f x ρ φ) (free : x.1 (f u) = false) (hit : u ∈ satVerts M)
    (c : ↥(Introduce.cells x)) (θ : ℚ ↪o ℚ)
    (pin : ∀ i : Pins x.1 (Fin m), scale φ (x.2.2.2.2 (token x.1 i)).val =
      scale θ (c.val (expose x.1 some i)).val)
    (fresh : scale θ (Introduce.value x (f u) c (.inl (f u))) = ρ u) :
    ∃ ψ, Rep M (.introV u td) f (canonical (Introduce.activate x (f u) c)) ρ ψ ∧
      readRanks (canonical (Introduce.activate x (f u) c)) ψ =
        (Introduce.oldValues x c ∪ {Introduce.newValue x c}).image (scale θ) := by
  let val := Introduce.value x (f u) c
  let y := Introduce.activate x (f u) c
  obtain ⟨β,hβ⟩ := unpack_scale val θ
  have copied (i : Pins x.1 (Fin m)) :
      scale β (y.2.2.2.2 (token x.1 i)).val = scale φ (x.2.2.2.2 (token x.1 i)).val := by
    refine (hβ (token x.1 i)).trans ?_
    rw [pin i]
    unfold val
    rw [Introduce.old_pin _ _ _ free] <;> rfl
  have rows : rowNet y β = rowNet x φ := by
    have score : scaled β ∘ segment y = scaled φ ∘ segment x := by
      funext i
      exact congrArg (fun z : ℚ => toLex (z,!x.2.2.2.1 i)) (copied (.inr i))
    rw [rowNet,rowNet,score] <;> rfl
  let parent := NiceTD.introV u td
  have ranks (v) (hv : v ∈ Graph.boundary M parent) :
      y.1 (f v) = true ∧ scale β (vertexRank y (f v)) = ρ v := by
    obtain ⟨mem,sat⟩ := mem_inter.mp hv
    rcases mem_insert.mp mem with eq|here
    · subst v
      refine ⟨by simp [y,Introduce.activate],?_⟩
      rw [← fresh]
      exact hβ (.inl (f u))
    · have bit := (ready.active v here).mpr sat
      exact ⟨by simp [y,Introduce.activate,bit],
        (copied (.inl ⟨f v,bit⟩)).trans (rep.ranks _ (mem_inter.mpr ⟨here,sat⟩))⟩
  obtain ⟨ψ,agree,image,eq⟩ := canonical_scale (B := ↥(Graph.boundary M parent)) y β
  have values : readRanks (canonical y) ψ =
      (Introduce.oldValues x c ∪ {Introduce.newValue x c}).image (scale θ) := by
    refine image.trans ((unpack_ranks y val rfl θ β hβ).trans ?_)
    exact congrArg (fun A : Finset ℕ => A.image (scale θ))
      (Introduce.active_values x (f u) c free)
  refine ⟨ψ,⟨rep.safe,rep.paired,?_,?_,?_⟩,values⟩
  · intro v hv
    exact (agree _ (ranks v hv).1).trans (ranks v hv).2
  · refine (eq (slots M parent f)).trans ?_
    rw [rows]
    exact rep.add_paths ready h fit free
  · have new : scale θ (Introduce.newValue x c) = ρ u := by
      simpa [Introduce.value,Introduce.newValue] using fresh
    rw [values,image_union,Introduce.oldValues,code_values x _ rfl some c.val φ θ pin,
      image_singleton,new]
    refine union_subset (Subset.trans rep.origin (image_subset_image (intro_ground M u td))) ?_
    exact singleton_subset_iff.mpr (mem_image.mpr
      ⟨u,mem_inter.mpr ⟨mem_insert_self _ _,hit⟩,rfl⟩)

theorem Realized.activate (h : (NiceTD.introV u td).SubtreeValid G t)
    (fit : Program.InjectiveOnBag (insert u td.bag) f) (ready : Ready M td f x)
    (a : Realized M td f x) (free : x.1 (f u) = false) (hit : u ∈ satVerts M)
    (c : ↥(Introduce.cells x)) :
    ∃ σ ψ, Rep M (.introV u td) f (canonical (Introduce.activate x (f u) c)) σ ψ ∧
      readRanks (canonical (Introduce.activate x (f u) c)) ψ =
        (Introduce.oldValues x c ∪ {Introduce.newValue x c}).image (scale unitScale) := by
  have sub : Program.InjectiveOnBag td.bag f := fun i hi j hj =>
    fit i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
  obtain ⟨r,α,old,pin⟩ := a.on_code sub x.1 rfl some c.val (mem_filter.mp c.property).2.2
  let val := Introduce.value x (f u) c
  let σ := fun v => if v = u then (val (.inl (f u)) : ℚ) else r v
  have rep : Rep M td f x σ α := old.replace h.2.2 (fun v hv =>
    if_neg (fun (eq : v = u) => h.1 (eq ▸ (mem_inter.mp hv).1)))
  obtain ⟨ψ,parent,values⟩ := rep.activate h fit ready free hit c unitScale pin
    (by simp [σ,val,unitScale,scale]; rfl)
  exact ⟨σ,ψ,parent,values⟩

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.isolated_iff
#print axioms URMForestLift.Reduction.Cut.Rep.add_paths
#print axioms URMForestLift.Reduction.Cut.intro_ground
#print axioms URMForestLift.Reduction.Cut.Rep.inactive
#print axioms URMForestLift.Reduction.Cut.Rep.activate
#print axioms URMForestLift.Reduction.Cut.Realized.activate
