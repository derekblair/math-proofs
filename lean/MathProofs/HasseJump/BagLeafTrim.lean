import MathProofs.HasseJump.BagLeafSmallRoot

/-! # Trimming an actual receipt to the forced message

Intersect both trees, preserving every fork, including those whose
bag becomes empty. The expansion is unchanged. Thus the reader never
has to solve another target after computing the child receipts.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide Select.Fatness

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B D F : Area n}
  {s : Target n} {p : Receipt n} {g b : GuideTree n}

theorem Fits.trim (f : Fits U A k s b) (keep : b.names ∩ A ⊆ D) :
    Fits U A k s (Select.Fatness.copy D ∅ b) := by
  induction f with
  | tip m =>
    rw [Select.Fatness.copy,inter_empty,union_empty]
    exact .tip (clip_choice m keep)
  | fork m _ _ il ir =>
    rw [GuideTree.names,union_inter_distrib_right,union_inter_distrib_right] at keep
    rw [Select.Fatness.copy,inter_empty,union_empty]
    exact .fork (clip_choice m (subset_union_left.trans keep))
      (il (subset_union_left.trans (subset_union_right.trans keep)))
      (ir (subset_union_right.trans (subset_union_right.trans keep)))

theorem Grafts.trim (d : Grafts A k b g) (D : Area n) :
    Grafts A k (Select.Fatness.copy D ∅ b) (Select.Fatness.copy D ∅ g) := by
  induction d with
  | tip => exact .tip _
  | fork _ _ il ir =>
    simp only [Select.Fatness.copy,inter_empty,union_empty]
    exact .fork il ir
  | @hide _ t u _ sm mask ih =>
    have eq : (Select.Fatness.copy D ∅ t).bag = t.bag ∩ D := by rw [copy_bag,inter_empty,union_empty]
    rw [Select.Fatness.copy,inter_empty,union_empty,← eq]
    refine .hide ih (sm.project D) ?_
    rw [copy_names,union_empty,eq]
    intro x hx
    obtain ⟨a,h⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mask (mem_inter.mpr ⟨(mem_inter.mp a).1,h⟩),(mem_inter.mp a).2⟩

theorem forks_copy (D : Area n) (g : GuideTree n) :
    forks (Select.Fatness.copy D ∅ g) = forks g := by
  induction g with
  | tip => rfl
  | fork _ _ _ il ir => rw [Select.Fatness.copy,forks,forks,il,ir]

def Receipt.trim (D : Area n) (p : Receipt n) : Receipt n :=
  ⟨p.expanded,Select.Fatness.copy D ∅ p.retained,Select.Fatness.copy D ∅ p.tree⟩

theorem Receipt.Good.trim (sym : ∀ x y, G x y = G y x)
    (h : Good G U A k s (B,F) p) :
    Good G U A k s (Direction.key G U s B) (p.trim (forced G U B s.boundary)) := by
  obtain ⟨e,f,d,v,eq⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have names := f.regions.2.trans e.regions.2
  have seed : s.boundary ⊆ p.tree.names := by rw [← names,← d.boundary]; exact inter_subset_left
  have sub : forced G U p.tree.bag s.boundary ⊆ p.tree.names :=
    union_subset p.tree.bag_subset_names (v.closedAt.spread_subset seed)
  exact ⟨e,f.trim (names.le.trans seeds_forced),d.trim _,
    v.clip subset_union_left sub (forced_closed sym),(clip_row subset_union_left sub).symm⟩

end HasseJump.Frontier.Detour.Leaf
