import MathProofs.HasseJump.BagLeafWeaveSearch
import MathProofs.HasseJump.BagLeafWeaveProject
import MathProofs.HasseJump.BagLeafWeaveLabel
import MathProofs.HasseJump.BagLeafWeaveLimits

/-! # General completeness of the compact binary guide reader -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

open Select

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P : Area n} {g d : GuideTree n}

/-- Every node has an offer comparing below the projection of one common
witness. Neither the input nor the output masks must lie at the root. -/
theorem project_certificate (sym : ∀ i j, G i j = G j i) (f : Fatness.Feasible G k g)
    (linked : ∀ W ∈ g.bags, OpenLinked G W) (link : d.Linked) (P : Area n) :
    ∃ o, Certificate G k (Price.price G) d P o ∧ Raises o.1 (goal k d P g) := by
  induction d generalizing P with
  | tip U =>
    have names : (Fatness.copy U ∅ g).names = U := by
      rw [Fatness.copy_names,f.2.1,union_empty,univ_inter]
    obtain ⟨q,s,m,b,h⟩ := exact_offer sym (show P ∩ U ⊆ U from inter_subset_right)
      (Fatness.copy_linked U ∅ f.1) names (copy_covers f.2.1 f.2.2.1 U)
      (Small.project (k := k) f.2.2.2 U)
    obtain ⟨ne,eq,ok,lab,_⟩ := catalogue_sound sym m
    obtain ⟨a,real,l,all,edges,_⟩ := (Leaf.mem_roots sym).mp b
    exact ⟨_,.tip ne eq ok lab real l all edges,
      compare_into h (leaf_limit g P U k) (profile_padded _ _ _)⟩
  | fork U l r il ir =>
    obtain ⟨x,left,hx⟩ := il link.1 U
    obtain ⟨y,right,hy⟩ := ir link.2.1 U
    have response : Responds (site G k (Price.price G) P U l r)
        (limit k l U) (limit k r U) (limit k (.fork U l r) P) g :=
      responds sym inter_subset_left inter_subset_left inter_subset_right
        (valid_global f.1 f.2.1 f.2.2.1) fun W m =>
          room_at (Price.rounds (linked W m) (f.2.2.2 W m) link P)
    obtain ⟨v,play,_,seen,a,b,up⟩ := response _ _ (.on hx) (.on hy)
    rw [f.2.1,univ_inter] at seen
    exact ⟨_,.fork left right play seen a b,up⟩

theorem complete (sym : ∀ i j, G i j = G j i)
    (h : TreewidthLE (fun x y => G x y = true) k) (link : d.Linked) (P : Area n) :
    ∃ o, Certificate G k (Price.price G) d P o := by
  obtain ⟨g,f,l⟩ := Fatness.all_openLinked (k := k) sym
    (Fatness.from_treewidth (fun _ _ e => e) h)
  obtain ⟨o,m,_⟩ := project_certificate sym f l link P
  exact ⟨o,m⟩

theorem certificate_iff (k : ℕ) (sym : ∀ i j, G i j = G j i)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    (∃ o, Certificate G k (Price.price G) d ∅ o) ↔ TreewidthLE (fun x y => G x y = true) k :=
  ⟨fun ⟨o,m⟩ => width sym link all edges ⟨o,m.accept sym⟩,fun h => complete sym h link ∅⟩

theorem search_iff (k : ℕ) (sym : ∀ i j, G i j = G j i)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    (search G k d sym link all edges).isSome = true ↔ TreewidthLE (fun x y => G x y = true) k :=
  (search_spec k sym link all edges).1.trans (certificate_iff k sym link all edges)

theorem search_none (k : ℕ) (sym : ∀ i j, G i j = G j i)
    (link : d.Linked) (all : d.names = univ) (edges : d.Covers G) :
    search G k d sym link all edges = none ↔ ¬ TreewidthLE (fun x y => G x y = true) k := by
  rw [← search_iff k sym link all edges]
  cases search G k d sym link all edges <;> simp

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
