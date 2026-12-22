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

end HasseJump
