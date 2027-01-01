import MathProofs.HasseJump.BagSelectCube
import MathProofs.HasseJump.BagSelectTally
import MathProofs.HasseJump.BagSelectUnrank

/-! # Local checks for a prefix of decisions

The guide sees every name, including those outside the queried vertex
set. These have to be uncoloured, so a request for a positive bit
there must fail. Repeated or inconsistent requests need no special case.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset

abbrev Query (n : ℕ) := PrefixRank.Decisions (Index.Key n)

variable {n : ℕ} {G H : Graph n} {V W U X S : Area n} {p : Query n} {z : Triple n}

instance (G : Graph n) (U X : Area n) : Decidable (Closed G U X) := by
  unfold Closed
  infer_instance

def Legal (G : Graph n) (V U : Area n) (p : Query n) (z : Triple n) : Prop :=
  z.1 ∩ V ⊆ U ∧ z.2.1 ∩ V ⊆ U \ z.1 ∧ z.2.2 ∩ V ⊆ U \ z.1 ∧
  (∀ x ∈ V, x ∈ z.2.1 → x ∉ z.2.2) ∧
  (∀ q ∈ p, q.1.1 ∈ V → Index.bit q.1 z = q.2) ∧
  Closed G (U \ z.1) z.2.1 ∧ Closed G (U \ z.1) z.2.2

instance (G : Graph n) (V U : Area n) (p : Query n) (z : Triple n) :
    Decidable (Legal G V U p z) := by
  unfold Legal
  infer_instance

theorem closed_local (g : Supported G V) :
    Closed G (U \ (S ∩ V)) (X ∩ V) ↔ Closed G (U \ S) X := by
  constructor
  · intro a x hx y hy e
    obtain ⟨m,t⟩ := mem_sdiff.mp hy
    exact (mem_inter.mp (a x (mem_inter.mpr ⟨hx,(g x y e).1⟩) y
      (mem_sdiff.mpr ⟨m,fun u => t (mem_inter.mp u).1⟩) e)).1
  intro a x hx y hy e
  obtain ⟨m,t⟩ := mem_sdiff.mp hy
  have v := (g x y e).2
  exact mem_inter.mpr ⟨a x (mem_inter.mp hx).1 y
    (mem_sdiff.mpr ⟨m,fun u => t (mem_inter.mpr ⟨u,v⟩)⟩) e,v⟩

theorem bit_mask {e : Index.Key n} (m : e.1 ∈ V) : Index.bit e (mask V z) = Index.bit e z := by
  unfold Index.bit
  split <;> simp [encode,mask,m]

theorem legal_local (g : Supported G V) :
    Legal G V U p (mask V z) ↔ Legal G V U p z := by
  have sub (Y : Area n) : Y ∩ V ⊆ U \ (z.1 ∩ V) ↔ Y ∩ V ⊆ U \ z.1 := by
    simp only [subset_iff,mem_sdiff,mem_inter]
    grind
  have apart : (∀ x ∈ V, x ∈ z.2.1 ∩ V → x ∉ z.2.2 ∩ V) ↔
      (∀ x ∈ V, x ∈ z.2.1 → x ∉ z.2.2) := by
    simp only [mem_inter]
    grind
  have bits : (∀ q ∈ p, q.1.1 ∈ V → Index.bit q.1 (mask V z) = q.2) ↔
      (∀ q ∈ p, q.1.1 ∈ V → Index.bit q.1 z = q.2) :=
    ⟨fun h q m v => (bit_mask v).symm.trans (h q m v),
      fun h q m v => (bit_mask v).trans (h q m v)⟩
  rw [Legal,Legal,bits]
  simp only [mask,sub,apart,closed_local g,inter_assoc,inter_self]

theorem closed_or :
    Closed (edgeOr G H) U X ↔ Closed G U X ∧ Closed H U X := by
  constructor
  · intro a
    exact ⟨fun x i y j e => a x i y j (Bool.or_eq_true_iff.mpr (.inl e)),
      fun x i y j e => a x i y j (Bool.or_eq_true_iff.mpr (.inr e))⟩
  rintro ⟨l,r⟩ x i y j e
  exact (Bool.or_eq_true_iff.mp e).elim (l x i y j) (r x i y j)

theorem legal_join :
    Legal (edgeOr G H) (V ∪ W) U p z ↔ Legal G V U p z ∧ Legal H W U p z := by
  have both : (∀ q ∈ p, q.1.1 ∈ V ∪ W → Index.bit q.1 z = q.2) ↔
      (∀ q ∈ p, q.1.1 ∈ V → Index.bit q.1 z = q.2) ∧
      (∀ q ∈ p, q.1.1 ∈ W → Index.bit q.1 z = q.2) := by
    simp only [mem_union]
    grind
  simp only [Legal,both,closed_or,inter_union_distrib_left,union_subset_iff,forall_mem_union]
  tauto

end HasseJump.Frontier.Detour.Select.Colour
