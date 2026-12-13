import MathProofs.FiveCycleRamsey.LayerPack

open Finset

namespace C5Radius

variable {V : Type*} (G : SimpleGraph V)

section Layers
variable [Fintype V]

noncomputable def layerA (r : V) : Finset V := by
  classical exact univ.filter (G.Adj r)

noncomputable def layerB (r : V) : Finset V := by
  classical exact univ.filter (fun x => x = r ∨ LayerTwo G r x)

noncomputable def layerB1 (r : V) : Finset V := by
  classical exact univ.filter (fun x => LayerTwo G r x ∧ Live G r x)

noncomputable def layerB0 (r : V) : Finset V := by
  classical exact univ.filter (fun x => x = r ∨ (LayerTwo G r x ∧ ¬ Live G r x))

@[simp] theorem memA (r x : V) : x ∈ layerA G r ↔ G.Adj r x := by
  classical simp [layerA]

@[simp] theorem memB (r x : V) : x ∈ layerB G r ↔ x = r ∨ LayerTwo G r x := by
  classical simp [layerB]

@[simp] theorem memB0 (r x : V) :
    x ∈ layerB0 G r ↔ x = r ∨ (LayerTwo G r x ∧ ¬ Live G r x) := by
  classical simp [layerB0]

@[simp] theorem memB1 (r x : V) :
    x ∈ layerB1 G r ↔ LayerTwo G r x ∧ Live G r x := by
  classical simp [layerB1]

end Layers

section Coloring
variable [LinearOrder V]

noncomputable def colorA (r : V) (x : V) : Fin 3 := by
  classical
  exact if hx : G.Adj r x then
    ⟨colorP4 (G.induce {x | G.Adj r x}) ⟨x, hx⟩, colorP4_lt _ _⟩ else 0

theorem colorA_valid [Fintype V] (hf : FiveFree G) (r : V) {x y : V}
    (hx : x ∈ layerA G r) (hy : y ∈ layerA G r) (adj : G.Adj x y) :
    colorA G r x ≠ colorA G r y := by
  classical
  have ax := (memA G r x).mp hx
  have ay := (memA G r y).mp hy
  simp only [colorA, ax, ay, dite_true]
  intro eq
  exact colorP4_proper _ (first_noP4 G hf r)
    (show (G.induce {x | G.Adj r x}).Adj ⟨x, ax⟩ ⟨y, ay⟩ from adj)
    (congrArg Fin.val eq)

noncomputable def color2 (r : V) (x : V) : Fin 3 := by
  classical
  exact if hx : LayerTwo G r x then
    ⟨colorP4 (G.induce {x | LayerTwo G r x}) ⟨x, hx⟩, colorP4_lt _ _⟩ else 0

theorem color2_valid (hf : FiveFree G) (r : V) {x y : V}
    (hx : LayerTwo G r x) (hy : LayerTwo G r y) (adj : G.Adj x y) :
    color2 G r x ≠ color2 G r y := by
  classical
  simp only [color2, hx, hy, dite_true]
  intro eq
  exact colorP4_proper _ (second_noP4 G hf r)
    (show (G.induce {x | LayerTwo G r x}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from adj)
    (congrArg Fin.val eq)

theorem ball_charge [Fintype V] (hf : FiveFree G) (r : V) :
    (layerB G r).card ≤ 3 * G.indepNum ∧
    (layerB G r).card + (layerA G r).card ≤ 4 * G.indepNum := by
  classical
  let B := layerB G r
  let B₀ := layerB0 G r
  let B₁ := layerB1 G r
  let A := layerA G r
  let g₁ := G.induce (B₁ : Set V)
  let : Fintype ↑(B₁ : Set V) := Fintype.ofFinite _
  obtain ⟨T, hT⟩ := g₁.exists_isNIndepSet_indepNum
  let T' := T.map (Function.Embedding.subtype (· ∈ (B₁ : Set V)))
  have Tsub : T' ⊆ B₁ := by
    intro v hv
    obtain ⟨u, _, e⟩ := mem_map.mp hv
    exact e ▸ u.property
  have Tcard : T'.card = g₁.indepNum := by simp [T', hT.card_eq]
  have properT : G.IsIndepSet T' := indep_map G hT.isIndepSet
  have bd₁ : B₁.card ≤ 3 * g₁.indepNum := by
    apply colored_induced_card G
    refine SimpleGraph.Coloring.mk (fun x => color2 G r x) ?_
    intro u v adj
    exact color2_valid G hf r ((memB1 G r u).mp u.property).1
      ((memB1 G r v).mp v.property).1 adj
  have Bdis : Disjoint B₀ B₁ := disjoint_left.mpr (by
    intro x hx hy
    obtain h | ⟨_, hn⟩ := (memB0 G r x).mp hx
    · exact ((memB1 G r x).mp hy).1.1 h
    · exact hn ((memB1 G r x).mp hy).2)
  have Bcup : B₀ ∪ B₁ = B := by
    ext x
    simp only [B₀, B₁, B, mem_union, memB0, memB1, memB]
    tauto
  have sep₀ : ∀ u ∈ B₀, ∀ v ∈ B₁, ¬ G.Adj u v := by
    intro u hu v hv e
    have tv := ((memB1 G r v).mp hv).1
    obtain t | ⟨_, no⟩ := (memB0 G r u).mp hu
    · exact tv.2.1 (t ▸ e)
    · exact no ⟨v, tv, e⟩
  have i₀ : G.IsIndepSet B₀ := by
    intro u hu v hv _ e
    obtain tu | ⟨lu, nu⟩ := (memB0 G r u).mp hu
    · obtain tv | ⟨lv, _⟩ := (memB0 G r v).mp hv
      · exact e.ne (tu.trans tv.symm)
      · exact lv.2.1 (tu ▸ e)
    · obtain tv | ⟨lv, _⟩ := (memB0 G r v).mp hv
      · exact lu.2.1 (tv ▸ e.symm)
      · exact nu ⟨v, lv, e⟩
  have q₀ := (union_indep i₀ properT (fun u hu v hv => sep₀ u hu v (Tsub hv))).card_le_indepNum
  rw [card_union_of_disjoint (Bdis.mono_right Tsub), Tcard] at q₀
  have dAT : Disjoint A T' := disjoint_left.mpr (by
    intro x ha ht
    exact ((memB1 G r x).mp (Tsub ht)).1.2.1 ((memA G r x).mp ha))
  let p (v : V) := if h : LayerTwo G r v then parent G h else r
  have only : ∀ u ∈ A, ∀ v ∈ T', G.Adj u v → u = p v := by
    intro u hu v hv uv
    obtain ⟨tv, ⟨w, tw, vw⟩⟩ := (memB1 G r v).mp (Tsub hv)
    rw [show p v = parent G tv by simp [p, tv]]
    exact unique_common_parent G hf tv tw vw ((memA G r u).mp hu) uv
      (parent_spec G tw).1 (parent_spec G tw).2 |>.trans (parents_eq G hf tv tw vw).symm
  have q₁ := pack_unique_parents dAT (colorA G r) p
    (fun u hu v hv e => colorA_valid G hf r hu hv e) properT only
  rw [Tcard] at q₁
  have Bsz : B.card = B₀.card + B₁.card := by rw [← Bcup, card_union_of_disjoint Bdis]
  change B.card ≤ _ ∧ B.card + A.card ≤ _
  omega

end Coloring

end C5Radius
