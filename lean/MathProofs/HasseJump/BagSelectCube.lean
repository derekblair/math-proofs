import MathProofs.HasseJump.BagSelectTriples
import MathProofs.HasseJump.BagSelectMass

/-! # Counting compatible assignments on two overlapping regions

The restrictions must agree on the overlap. In the opposite direction
take componentwise unions. Only a single bag needs its explicit cube.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset

variable {n : ℕ} {V W A : Area n} {x y : Triple n}

def cube (V : Area n) : Finset (Triple n) :=
  V.powerset ×ˢ V.powerset ×ˢ V.powerset

def mask (V : Area n) (x : Triple n) : Triple n :=
  (x.1 ∩ V,x.2.1 ∩ V,x.2.2 ∩ V)

def paste (x y : Triple n) : Triple n :=
  (x.1 ∪ y.1,x.2.1 ∪ y.2.1,x.2.2 ∪ y.2.2)

theorem mem_cube : x ∈ cube V ↔ x.1 ⊆ V ∧ x.2.1 ⊆ V ∧ x.2.2 ⊆ V := by
  simp only [cube,mem_product,mem_powerset]

theorem mask_mem (V : Area n) (x : Triple n) : mask V x ∈ cube V :=
  mem_cube.mpr ⟨inter_subset_right,inter_subset_right,inter_subset_right⟩

theorem mask_sub (h : A ⊆ V) (x : Triple n) : mask A (mask V x) = mask A x := by
  simp only [mask,inter_assoc,inter_eq_right.mpr h]

theorem mask_eq (h : x ∈ cube V) : mask V x = x := by
  obtain ⟨a,b,c⟩ := mem_cube.mp h
  simp only [mask,inter_eq_left.mpr a,inter_eq_left.mpr b,inter_eq_left.mpr c]

theorem paste_mask (h : x ∈ cube (V ∪ W)) : paste (mask V x) (mask W x) = x := by
  simpa only [paste,mask,inter_union_distrib_left] using mask_eq h

theorem mask_paste (hx : x ∈ cube V) (hy : y ∈ cube W)
    (eq : mask (V ∩ W) x = mask (V ∩ W) y) : mask V (paste x y) = x := by
  have one {s t : Area n} (hs : s ⊆ V) (ht : t ⊆ W)
      (e : s ∩ (V ∩ W) = t ∩ (V ∩ W)) : (s ∪ t) ∩ V = s := by
    ext v
    constructor
    · intro h
      obtain ⟨i,m⟩ := mem_inter.mp h
      rcases mem_union.mp i with a | b
      · exact a
      · have j : v ∈ t ∩ (V ∩ W) := mem_inter.mpr ⟨b,mem_inter.mpr ⟨m,ht b⟩⟩
        rw [← e] at j
        exact (mem_inter.mp j).1
    exact fun a => mem_inter.mpr ⟨mem_union_left _ a,hs a⟩
  obtain ⟨a,b,c⟩ := mem_cube.mp hx
  obtain ⟨u,v,w⟩ := mem_cube.mp hy
  simp only [mask,Prod.mk.injEq] at eq
  exact Prod.ext (one a u eq.1) (Prod.ext (one b v eq.2.1) (one c w eq.2.2))

def pairs (V W : Area n) :=
  (cube V ×ˢ cube W).filter fun p => mask (V ∩ W) p.1 = mask (V ∩ W) p.2

theorem pair_masks {p : Triple n × Triple n} (h : p ∈ pairs V W) :
    paste p.1 p.2 ∈ cube (V ∪ W) ∧
      (mask V (paste p.1 p.2),mask W (paste p.1 p.2)) = p := by
  obtain ⟨m,e⟩ := mem_filter.mp h
  obtain ⟨l,r⟩ := mem_product.mp m
  obtain ⟨a,b,c⟩ := mem_cube.mp l
  obtain ⟨u,v,w⟩ := mem_cube.mp r
  refine ⟨mem_cube.mpr ⟨union_subset_union a u,union_subset_union b v,
    union_subset_union c w⟩,Prod.ext (mask_paste l r e) ?_⟩
  have comm : paste p.1 p.2 = paste p.2 p.1 := by simp only [paste,union_comm]
  rw [comm]
  exact mask_paste r l (by rw [inter_comm]; exact e.symm)

theorem sum_cube (V W : Area n) (f : Triple n → Triple n → ℕ) :
    (∑ x ∈ cube V, ∑ y ∈ cube W,
      if mask (V ∩ W) x = mask (V ∩ W) y then f x y else 0) =
      ∑ z ∈ cube (V ∪ W), f (mask V z) (mask W z) := by
  rw [← sum_product' _ _ (fun x y => if mask (V ∩ W) x = mask (V ∩ W) y then f x y else 0),
    ← sum_filter]
  symm
  refine sum_bij (fun z _ => (mask V z,mask W z)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z _
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mask_mem _ _,mask_mem _ _⟩,
      (mask_sub inter_subset_left z).trans (mask_sub inter_subset_right z).symm⟩
  · intro x hx y hy eq
    exact (paste_mask hx).symm.trans ((congrArg (fun p => paste p.1 p.2) eq).trans
      (paste_mask hy))
  intro p hp
  exact ⟨_,(pair_masks hp).1,(pair_masks hp).2⟩

end HasseJump.Frontier.Detour.Select.Colour
