import MathProofs.HasseJump.BagLeafWeaveFit

/-! # Fitting keeps every old bag verbatim and adds at most the target fork count -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {g l r x y z : GuideTree n} {s t : Target n} {B : Area n}

structure Growth (g z : GuideTree n) (s : Target n) : Prop where
  bags : g.bags ⊆ z.bags
  lower : forks g ≤ forks z
  upper : forks z ≤ forks g + volume s

theorem Growth.same (g : GuideTree n) (s : Target n) : Growth g g s :=
  ⟨subset_rfl,le_rfl,Nat.le_add_right _ _⟩

theorem grow_fork (p : l.bags ⊆ x.bags) (q : r.bags ⊆ y.bags) :
    (GuideTree.fork B l r).bags ⊆ (GuideTree.fork B x y).bags :=
  insert_subset_insert B (union_subset_union p q)

theorem trials_growth {f : Adjust n} (ok : ∀ x u, Growth x (f x u) u)
    (m : z ∈ trials f g s) : Growth g z s := by
  rw [trials,List.mem_cons,List.mem_append] at m
  rcases m with rfl | m | m
  · exact .same _ _
  · cases g with
    | tip => cases m
    | fork B x y =>
      rw [below,List.mem_cons] at m
      rcases m with rfl|m
      · obtain ⟨h,a,b⟩ := ok x s
        exact ⟨grow_fork h subset_rfl,by simp only [forks]; omega,by simp only [forks]; omega⟩
      cases s with
      | tip => cases m
      | fork C i a b =>
        obtain rfl := List.mem_singleton.mp m
        obtain ⟨p,l,u⟩ := ok x a
        obtain ⟨q,r,v⟩ := ok y b
        exact ⟨grow_fork p q,by simp only [forks]; omega,by simp only [forks,volume]; omega⟩
  cases s with
  | tip => cases m
  | fork C i a b =>
    obtain rfl := List.mem_singleton.mp m
    obtain ⟨p,l,u⟩ := ok g a
    exact ⟨p.trans (subset_union_left.trans (subset_insert _ _)),
      by simp only [forks]; omega,by simp only [forks,volume]; omega⟩

theorem adjust_growth (U A : Area n) (k d : ℕ) (g : GuideTree n) (s : Target n) :
    Growth g (adjust U A k d g s) s := by
  induction d generalizing g s with
  | zero => exact .same _ _
  | succ d ih =>
    rw [adjust]
    cases e : (trials (adjust U A k d) g s).find? (fun z => detect U A k z s) with
    | none => exact .same _ _
    | some z => exact trials_growth ih (List.mem_of_find?_eq_some e)

theorem fit_growth (U A : Area n) (k : ℕ) (g : GuideTree n) (s : Target n) :
    Growth g (fit U A k g s) s := adjust_growth _ _ _ _ _ _

theorem fit_fixed {U A : Area n} (r : Realizes U A k s g) : fit U A k g s = g := by
  simp [fit,adjust,trials,detect_complete r]

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
