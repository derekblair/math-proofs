import MathProofs.HasseJump.BagLeafMessage

/-! # Exposing a bag in a hidden component

Follow one name of the component until the first bag meeting the
component. Every skipped bag lies in the original root bag. Thus the
child test still holds against that original bag. The child containing
the chosen name must contain its entire residual component.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U B C : Area n}

theorem expose (sym : ∀ x y, G x y = G y x) (comp : C ∈ Guide.residual (induced G U) U B)
    (m : (B,B ∪ C) ∈ hidden G U k) :
    ∃ D, D ⊆ B ∪ C ∧ D.card ≤ k+1 ∧ (D ∩ C).Nonempty ∧
      allows G U B (D,D ∪ C) = true ∧ (D,D ∪ C) ∈ hidden G U k := by
  obtain ⟨z,hz,shape⟩ := residual_mem comp
  have off : z ∉ B := (mem_sdiff.mp hz).2
  have zc : z ∈ C := by rw [shape]; exact mem_sideOf_self off
  have descend (a : GuideTree n) :
      z ∈ a.names → a.names ⊆ B ∪ C → Small k a → Valid G U a →
        allows G U B (row a) = true →
      ∃ t : GuideTree n, z ∈ t.names ∧ t.names ⊆ B ∪ C ∧ Small k t ∧
        Valid G U t ∧ allows G U B (row t) = true ∧ (t.bag ∩ C).Nonempty := by
    induction a with
    | tip W =>
      intro anchor sub sm v ok
      exact ⟨.tip W,anchor,sub,sm,v,ok,z,mem_inter.mpr ⟨anchor,zc⟩⟩
    | fork W l r il ir =>
      intro anchor sub sm v ok
      by_cases hit : (W ∩ C).Nonempty
      · exact ⟨.fork W l r,anchor,sub,sm,v,ok,hit⟩
      change z ∈ W ∪ (l.names ∪ r.names) at anchor
      change W ∪ (l.names ∪ r.names) ⊆ B ∪ C at sub
      have skipped : W ⊆ B := by
        intro x hx
        exact (mem_union.mp (sub (mem_union_left _ hx))).resolve_right
          (fun xc => hit ⟨x,mem_inter.mpr ⟨hx,xc⟩⟩)
      have up : B ∩ (W ∪ (l.names ∪ r.names)) ⊆ W := (of_decide_eq_true ok).1
      have down (u : GuideTree n) (inc : u.names ⊆ W ∪ (l.names ∪ r.names))
          (p : allows G U W (row u) = true) : allows G U B (row u) = true := by
        rw [allows,decide_eq_true_eq] at p ⊢
        refine ⟨?_,?_⟩
        · intro x hx
          obtain ⟨b,i⟩ := mem_inter.mp hx
          exact p.1 (mem_inter.mpr ⟨up (mem_inter.mpr ⟨b,inc i⟩),i⟩)
        intro x hx
        obtain ⟨i,b⟩ := mem_sdiff.mp hx
        exact p.2 x (mem_sdiff.mpr ⟨i,fun w => b (skipped w)⟩)
      obtain ⟨_,sl,sr⟩ := small_fork.mp sm
      obtain ⟨_,vl,vr,al,ar,_⟩ := (valid_fork sym).mp v
      have away : z ∉ W := fun w => hit ⟨z,mem_inter.mpr ⟨w,zc⟩⟩
      rcases mem_union.mp ((mem_union.mp anchor).resolve_left away) with left | right
      · have inc : l.names ⊆ W ∪ (l.names ∪ r.names) := subset_union_left.trans subset_union_right
        exact il left (inc.trans sub) sl vl (down l inc al)
      have inc : r.names ⊆ W ∪ (l.names ∪ r.names) := subset_union_right.trans subset_union_right
      exact ir right (inc.trans sub) sr vr (down r inc ar)
  obtain ⟨g,sm,v,eq⟩ := (mem_hidden sym).mp m
  have root : B = g.bag := (Prod.mk.inj eq).1
  have names : B ∪ C = g.names := (Prod.mk.inj eq).2
  have pass : allows G U B (row g) = true := by
    rw [root]
    exact (child_valid v.1 v.2.1 inter_subset_left v.2.2).2
  obtain ⟨t,anchor,sub,st,vt,ok,hit⟩ :=
    descend g (by rw [← names]; exact mem_union_right _ zc) names.ge sm v pass
  have closed : ClosedAt G U B t.names := by
    intro x hx y e
    obtain ⟨_,hy,edge⟩ := induced_iff.mp e
    exact (of_decide_eq_true ok).2 x hx y hy edge
  have all : C ⊆ t.names := by
    intro x hx
    exact closed.spread_subset (subset_refl t.names)
      (mem_spread.mpr ⟨z,mem_sdiff.mpr ⟨anchor,off⟩,by rw [← shape]; exact hx⟩)
  have same : t.names = t.bag ∪ C := by
    refine Subset.antisymm ?_ (union_subset t.bag_subset_names all)
    intro x hx
    rcases mem_union.mp (sub hx) with b | c
    · exact mem_union_left _ ((of_decide_eq_true ok).1 (mem_inter.mpr ⟨b,hx⟩))
    exact mem_union_right _ c
  have size := st t.bag (by cases t <;> simp [GuideTree.bag,GuideTree.bags])
  have out : row t = (t.bag,t.bag ∪ C) := Prod.ext rfl same
  refine ⟨t.bag,t.bag_subset_names.trans sub,size,hit,?_⟩
  rw [← out]
  exact ⟨ok,hidden_complete sym st vt⟩

end HasseJump.Frontier.Detour.Leaf.Direction
