import MathProofs.HasseJump.BagLeafAdhesionSplice
import MathProofs.HasseJump.BagLeafHidden

/-! # Completing only the intersections across edges of a guide

Include the incoming adhesion, using the empty parent above the root.
All added edges are covered by the original guide. Each local problem
may use a bag smaller than the original guide bag at every position.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {S P B : Area n}
  {d g l r : GuideTree n} {x y : Fin n}

def adhesions : GuideTree n → Area n → Finset (Area n)
  | .tip U, P => {P ∩ U}
  | .fork W l r, P => insert (P ∩ W) (adhesions l W ∪ adhesions r W)

theorem incoming_mem (d : GuideTree n) (P : Area n) :
    P ∩ d.bag ∈ adhesions d P := by
  cases d <;> simp [GuideTree.bag,adhesions]

theorem adhesion_in_bag (m : S ∈ adhesions d P) : ∃ W ∈ d.bags, S ⊆ W := by
  induction d generalizing P with
  | tip U =>
    rw [adhesions,mem_singleton] at m
    rw [m]
    exact ⟨U,mem_singleton_self _,inter_subset_right⟩
  | fork W l r il ir =>
    rw [adhesions] at m
    rcases mem_insert.mp m with rfl | h
    · exact ⟨_,mem_insert_self _ _,inter_subset_right⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨Q,q,s⟩ := il h
      exact ⟨Q,mem_insert_of_mem (mem_union_left _ q),s⟩
    obtain ⟨Q,q,s⟩ := ir h
    exact ⟨Q,mem_insert_of_mem (mem_union_right _ q),s⟩

def fillAdhesions (G : Fin n → Fin n → Bool) (d : GuideTree n) (x y : Fin n) : Bool :=
  G x y || decide (x ≠ y ∧ ∃ S ∈ adhesions d ∅, x ∈ S ∧ y ∈ S)

theorem fillAdhesions_iff :
    fillAdhesions G d x y = true ↔ G x y = true ∨
      (x ≠ y ∧ ∃ S ∈ adhesions d ∅, x ∈ S ∧ y ∈ S) := by
  simp [fillAdhesions]

theorem fillAdhesions_sym (sym : ∀ x y, G x y = G y x) :
    ∀ x y, fillAdhesions G d x y = fillAdhesions G d y x := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  rw [fillAdhesions_iff,fillAdhesions_iff,sym a b,ne_comm]
  constructor
  · rintro (e | ⟨ne,T,m,u,v⟩)
    · exact Or.inl e
    exact Or.inr ⟨ne,T,m,v,u⟩
  rintro (e | ⟨ne,T,m,u,v⟩)
  · exact Or.inl e
  exact Or.inr ⟨ne,T,m,v,u⟩

theorem covers_fillAdhesions (c : d.Covers G) : d.Covers (fillAdhesions G d) := by
  intro a ha b hb e
  rcases fillAdhesions_iff.mp e with old | ⟨_,T,m,u,v⟩
  · exact c a ha b hb old
  obtain ⟨W,w,sub⟩ := adhesion_in_bag m
  exact ⟨W,w,sub u,sub v⟩

def CliqueAdhesions (G : Fin n → Fin n → Bool) (d : GuideTree n) (P : Area n) : Prop :=
  ∀ S ∈ adhesions d P, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G a b = true

theorem complete_adhesions : CliqueAdhesions (fillAdhesions G d) d ∅ :=
  fun S m _ a _ b ne => fillAdhesions_iff.mpr (.inr ⟨ne,S,m,a,b⟩)

theorem fillAdhesions_eq (cl : CliqueAdhesions G d ∅) : fillAdhesions G d = G := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  rw [fillAdhesions_iff]
  refine ⟨?_,Or.inl⟩
  rintro (e | ⟨ne,T,m,u,v⟩)
  · exact e
  exact cl T m a u b v ne

theorem CliqueAdhesions.left (cl : CliqueAdhesions G (.fork B l r) P) :
    CliqueAdhesions G l B :=
  fun _ m => cl _ (mem_insert_of_mem (mem_union_left _ m))

theorem CliqueAdhesions.right (cl : CliqueAdhesions G (.fork B l r) P) :
    CliqueAdhesions G r B :=
  fun _ m => cl _ (mem_insert_of_mem (mem_union_right _ m))

/-- One local call. A parent intersection is prescribed at the root. -/
structure LocalPiece (G : Fin n → Fin n → Bool) (k : ℕ) (U P : Area n) (g : GuideTree n) :
    Prop where
  linked : g.Linked
  names : g.names = U
  covers : g.Covers G
  small : Small k g
  up : P ∩ U ⊆ g.bag

/-- Below the current node we preserve every edge previously witnessed
there, including an edge whose ends occur together in several pieces. -/
structure Glued (G : Fin n → Fin n → Bool) (k : ℕ) (d : GuideTree n) (P : Area n)
    (g : GuideTree n) : Prop where
  linked : g.Linked
  names : g.names = d.names
  small : Small k g
  up : P ∩ d.bag ⊆ g.bag
  preserves : ∀ W ∈ d.bags, ∀ x ∈ W, ∀ y ∈ W, G x y = true →
    ∃ Q ∈ g.bags, x ∈ Q ∧ y ∈ Q

theorem LocalPiece.tip (a : LocalPiece G k B P g) : Glued G k (.tip B) P g := by
  refine ⟨a.linked,a.names,a.small,a.up,?_⟩
  intro W m u hu v hv e
  rw [show W = B from mem_singleton.mp m] at hu hv
  exact a.covers u (a.names.symm ▸ hu) v (a.names.symm ▸ hv) e

theorem Glued.covers (a : Glued G k d P g) (c : d.Covers G) : g.Covers G := by
  intro u hu v hv e
  obtain ⟨W,m,b,f⟩ := c u (a.names ▸ hu) v (a.names ▸ hv) e
  exact a.preserves W m u b v f e

end HasseJump.Frontier.Detour.Leaf
