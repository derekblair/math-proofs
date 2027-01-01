import MathProofs.HasseJump.BagLeafMove

/-! # Comparing actual leaf bags to a target

Read exact loads from retained bags. A grid step advances both sides,
only the actual side, or only the proposed side. One-sided steps use
empty padding, and neither can make a terminal position repeat.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {s t u : Target n} {b g : GuideTree n}

inductive Raises : Target n → Target n → Prop where
  | tip {C i j} : i ≤ j → Raises (.tip C i) (.tip C j)
  | fork {C i j a b s t} : i ≤ j → Raises a s → Raises b t →
      Raises (.fork C i a b) (.fork C j s t)
  | left {C i j a s t} : i ≤ j → Raises a (.fork C j s t) →
      Raises (.fork C i a (.tip ∅ 0)) (.fork C j s t)
  | right {C i j a s t} : i ≤ j → Raises (.fork C i s t) a →
      Raises (.fork C i s t) (.fork C j a (.tip ∅ 0))

theorem Raises.refl (s : Target n) : Raises s s := by
  induction s with
  | tip => exact .tip le_rfl
  | fork _ _ _ _ il ir => exact .fork le_rfl il ir

theorem Raises.rows (sym : ∀ x y, G x y = G y x) (e : Raises s t) :
    targetRows G U A k s ⊆ targetRows G U A k t := by
  induction e with
  | tip le =>
    simp only [targetRows,fullRows,fixedRows,table]
    exact mount_mono (image_mono _ (choices_le le))
  | fork le _ _ il ir => exact fork_le sym le il ir
  | left le _ ih => exact absorb sym le ih
  | right le _ ih =>
    intro v m
    exact duplicate sym (ih m) (choices_le le (root_choice sym m))

theorem Raises.roots (sym : ∀ x y, G x y = G y x) (e : Raises s t) :
    Leaf.roots G U A k s ⊆ Leaf.roots G U A k t :=
  image_mono _ (filter_subset_filter _ (e.rows sym))

def actual (A : Area n) : GuideTree n → Target n
  | .tip B => .tip (B ∩ A) (B \ A).card
  | .fork B l r => .fork (B ∩ A) (B \ A).card (actual A l) (actual A r)

theorem Fits.padding (f : Fits U A k (.tip ∅ 0) b) : actual A b = .tip ∅ 0 := by
  cases f with
  | tip m =>
    obtain ⟨_,eq,bound,_⟩ := mem_filter.mp m
    rw [actual,eq,Nat.eq_zero_of_le_zero bound]

theorem Fits.raises (e : Expansion s u) (f : Fits U A k u b) : Raises (actual A b) s := by
  induction e generalizing b with
  | tip =>
    cases f with
    | tip m =>
      obtain ⟨_,eq,le,_⟩ := mem_filter.mp m
      rw [actual,eq]
      exact .tip le
  | fork _ _ il ir =>
    cases f with
    | fork m l r =>
      obtain ⟨_,eq,le,_⟩ := mem_filter.mp m
      rw [actual,eq]
      exact .fork le (il l) (ir r)
  | more _ ih =>
    cases f with
    | fork m l r =>
      obtain ⟨_,eq,le,_⟩ := mem_filter.mp m
      rw [actual,eq,r.padding]
      exact .left le (ih l)

theorem Grafts.subset (d : Grafts A k b g) : b.bags ⊆ g.bags := by
  induction d with
  | tip => exact subset_rfl
  | fork _ _ il ir => exact insert_subset_insert _ (union_subset_union il ir)
  | hide _ _ _ ih => exact ih.trans (subset_union_left.trans (subset_insert _ _))

theorem actual_fits (h : ∀ W ∈ b.bags, W ⊆ U ∧ W.card ≤ k+1) : Fits U A k (actual A b) b := by
  induction b with
  | tip B =>
    obtain ⟨sub,small⟩ := h B (mem_singleton_self _)
    exact .tip (mem_filter.mpr ⟨mem_powerset.mpr sub,rfl,le_rfl,small⟩)
  | fork B l r il ir =>
    obtain ⟨sub,small⟩ := h B (mem_insert_self _ _)
    exact .fork (mem_filter.mpr ⟨mem_powerset.mpr sub,rfl,le_rfl,small⟩)
      (il fun _ m => h _ (mem_insert_of_mem (mem_union_left _ m)))
      (ir fun _ m => h _ (mem_insert_of_mem (mem_union_right _ m)))

theorem Expansion.refl (s : Target n) : Expansion s s := by
  induction s with
  | tip => exact .tip _ _
  | fork _ _ _ _ il ir => exact .fork il ir

/-- Exact retained loads below the proposal, with no expansion in the specification. -/
theorem roots_compare (sym : ∀ x y, G x y = G y x) :
    B ∈ roots G U A k s ↔ ∃ b g, Raises (actual A b) s ∧ Grafts A k b g ∧
      g.Linked ∧ g.names = U ∧ g.Covers G ∧ Small k g ∧ g.bag = B := by
  constructor
  · intro h
    obtain ⟨g,⟨u,e,f⟩,l,all,c,eq⟩ := (mem_roots sym).mp h
    obtain ⟨b,hb,d⟩ := fixed_iff.mp f
    exact ⟨b,g,hb.raises e,d,l,all,c,f.small,eq⟩
  rintro ⟨b,g,le,d,l,all,c,small,eq⟩
  have h : Fits U A k (actual A b) b := actual_fits fun W m =>
    ⟨(GuideTree.subset_names_of_bag (d.subset m)).trans all.le,small W (d.subset m)⟩
  exact le.roots sym ((mem_roots sym).mpr ⟨g,⟨_,.refl _,fixed_iff.mpr ⟨b,h,d⟩⟩,l,all,c,eq⟩)

end HasseJump.Frontier.Detour.Leaf
