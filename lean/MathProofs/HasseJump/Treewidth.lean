import MathProofs.HasseJump.Hardness

/-! # Rooted tree decompositions and Hasse treewidth

We permit a forest of bags (one can add an empty common root). A vertex has a
highest occurrence, and occurs everywhere from each occurrence up to that one.
Widths are truncated at zero for the empty graph. -/

namespace HasseJump

open Finset HasseTreedepth Param

variable {V : Type} {G : V → V → Prop} {t d : ℕ}

/-- A finite forest of bags with vertex coverage, edge coverage and running intersection. -/
structure Decomposition (G : V → V → Prop) (t : ℕ) where
  Node : Type
  finite : Finite Node
  height : ℕ
  forest : ElimForest Node (fun _ _ => False) height
  bag : Node → Finset V
  small : ∀ i, (bag i).card ≤ t + 1
  home : V → Node
  occurs : ∀ x, x ∈ bag (home x)
  above : ∀ i x, x ∈ bag i → Anc forest.parent i (home x)
  connected : ∀ i j x, x ∈ bag i → Anc forest.parent i j →
    Anc forest.parent j (home x) → x ∈ bag j
  edge : ∀ x y, G x y → ∃ i, x ∈ bag i ∧ y ∈ bag i

def TreewidthLE (G : V → V → Prop) (t : ℕ) := Nonempty (Decomposition G t)

noncomputable def treewidth (G : V → V → Prop) := sInf {t | TreewidthLE G t}

variable [Fintype V]

open scoped Classical in
noncomputable def ancestorBag (F : ElimForest V G d) (x : V) : Finset V :=
  univ.filter (Anc F.parent x)

@[simp] theorem mem_ancestorBag (F : ElimForest V G d) (x y : V) :
    y ∈ ancestorBag F x ↔ Anc F.parent x y := by simp [ancestorBag]

theorem card_ancestorBag (F : ElimForest V G d) (x : V) :
    (ancestorBag F x).card ≤ F.depth x := by
  classical
  induction n : F.depth x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hp : F.parent x with
    | none =>
      have hs : ancestorBag F x ⊆ {x} := by
        intro y hy
        rcases (mem_ancestorBag F x y |>.mp hy).cases_head with he | ⟨z, hz, _⟩
        · simp [he]
        · exact absurd (hp.symm.trans hz) (by simp)
      simpa [← n, F.depth_root x hp] using card_le_card hs
    | some p =>
      have hs : ancestorBag F x ⊆ insert x (ancestorBag F p) := by
        intro y hy
        rcases (mem_ancestorBag F x y |>.mp hy).cases_head with he | ⟨z, hz, ha⟩
        · simp [he]
        · obtain rfl := Option.some.inj (hp.symm.trans hz)
          exact mem_insert_of_mem ((mem_ancestorBag _ _ _).mpr ha)
      have hd := F.depth_parent x p hp
      exact (card_le_card hs).trans ((card_insert_le _ _).trans
        ((Nat.add_le_add_right (ih (F.depth p) (by omega) p rfl) 1).trans (by omega)))

theorem treewidthLE_of_treedepth (h : TreedepthLE G d) : TreewidthLE G (d - 1) := by
  obtain ⟨F⟩ := h
  refine ⟨⟨V, inferInstance, d, F.mono (fun _ _ h => False.elim h) le_rfl,
    ancestorBag F, fun i => (card_ancestorBag F i).trans ((F.depth_le i).trans (by omega)),
    id, fun x => (mem_ancestorBag _ _ _).mpr .refl,
    fun i x hx => (mem_ancestorBag _ _ _).mp hx,
    fun _ _ _ _ _ h => (mem_ancestorBag _ _ _).mpr h, ?_⟩⟩
  intro x y hxy
  rcases F.comparable x y hxy with h | h
  · exact ⟨x, (mem_ancestorBag _ _ _).mpr .refl, (mem_ancestorBag _ _ _).mpr h⟩
  · exact ⟨y, (mem_ancestorBag _ _ _).mpr h, (mem_ancestorBag _ _ _).mpr .refl⟩

theorem treewidth_attained (G : V → V → Prop) : TreewidthLE G (treewidth G) :=
  csInf_mem (s := {t : ℕ | TreewidthLE G t})
    ⟨_, treewidthLE_of_treedepth (treedepthLE_card G)⟩

theorem tw_le_td (P : PosetCode) : treewidth (HasseAdj P.rel) ≤ P.td := by
  have h : TreedepthLE (HasseAdj P.rel) P.td :=
    csInf_mem (s := {d : ℕ | TreedepthLE (HasseAdj P.rel) d})
      ⟨_, treedepthLE_card _⟩
  exact (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.rel) t})
    (treewidthLE_of_treedepth h)).trans (Nat.sub_le _ _)

noncomputable def heightTwoTw : Parameterized :=
  heightTwoTd.withParam fun q => treewidth (HasseAdj q.1.code.rel)

theorem fpt_of_w1_of_minJump_tw (M : CostModel)
    (hmin : FPTComputable M heightTwoTw fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) : ∀ P, W1 M P → FPT M P :=
  fpt_of_w1 M (fpt_of_w1_of_minJump M
    (hmin.withParam (P := heightTwoTw) (κ := heightTwoTd.param) (g := id) (fun q => tw_le_td q.1.code)))

/-- Pull bags back along the projection from the two copies. -/
noncomputable def doubleBags {W : Type} (D : Decomposition G t) (e : W ≃ V × Bool)
    (H : W → W → Prop) (h : ∀ x y, H x y → (e x).1 = (e y).1 ∨ G (e x).1 (e y).1) :
    Decomposition H (2 * t + 1) := by
  classical
  let B := fun i => ((D.bag i) ×ˢ (univ : Finset Bool)).map e.symm.toEmbedding
  have mem (i) (x : W) : x ∈ B i ↔ (e x).1 ∈ D.bag i := by
    rw [show B i = _ from rfl, mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using (mem_product.mp ha).1
    · intro hx
      exact ⟨e x, mem_product.mpr ⟨hx, mem_univ _⟩, e.symm_apply_apply _⟩
  refine ⟨D.Node, D.finite, D.height, D.forest, B, ?_, fun x => D.home (e x).1,
    fun x => (mem _ _).mpr (D.occurs _),
    fun i x hx => D.above _ _ ((mem _ _).mp hx),
    fun i j x hx hij hj => (mem _ _).mpr (D.connected _ _ _ ((mem _ _).mp hx) hij hj), ?_⟩
  · intro i
    simp only [B, card_map, card_product, card_univ, Fintype.card_bool]
    have := D.small i
    omega
  · intro x y hxy
    simp only [mem]
    rcases h x y hxy with he | hg
    · rw [he]
      exact ⟨_, D.occurs _, D.occurs _⟩
    · exact D.edge _ _ hg

theorem tw_liftCode (P : PosetCode) :
    treewidth (HasseAdj (liftCode P).rel) ≤ 2 * treewidth (HasseAdj P.rel) + 1 := by
  obtain ⟨D⟩ := treewidth_attained (HasseAdj P.rel)
  refine Nat.sInf_le (s := {t | TreewidthLE (HasseAdj (liftCode P).rel) t})
    ⟨doubleBags D (copyE P).symm (HasseAdj (liftCode P).rel) ?_⟩
  intro x y h
  rcases h with h | h
  · exact ((rel_liftCode P x y).mp h.1).2.2.imp_right Or.inl
  · exact ((rel_liftCode P y x).mp h.1).2.2.imp Eq.symm Or.inr

end HasseJump
