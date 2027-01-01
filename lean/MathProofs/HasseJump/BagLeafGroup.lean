import MathProofs.HasseJump.BagLeafPrune

/-! # Grouping retained children

A sole child with unchanged mask must be nonterminal, since its subtree
contains a new boundary name. Prepend the load to that child's word.
Otherwise start a new group. At a binary fork each child omits the
fresh names of the other child, even if both masks equal the parent.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A B C N : Area n}
  {q p : Shape n} {s t : Target n} {l r : GuideTree n}

theorem group_one (ok : q.clean = true) (lab : Labels k false q s)
    (fresh : (q.names \ C).Nonempty) (up : C ∩ q.names ⊆ q.mask)
    (small : C.card + i ≤ k+1) :
    ∃ u : Shape n, u ≠ .pad ∧ u.clean = true ∧ u.mask = C ∧ u.names = C ∪ q.names ∧
      Labels k false u (.fork C i s (.tip ∅ 0)) := by
  by_cases eq : C = q.mask
  · subst C
    cases lab with
    | pad => simp [Shape.names,Shape.mask] at fresh
    | tip => simp [Shape.names,Shape.mask] at fresh
    | @fork D l r a b w bound ne _ cap la lb =>
      have sub := (Shape.fork D l r).mask_sub
      refine ⟨.fork D l r,by simp,ok,rfl,(union_eq_right.mpr sub).symm,?_⟩
      change D.card + i ≤ k+1 at small
      have big : Labels k false (.fork D l r) (segment D a b (i :: w)) :=
        .fork bound (by simp) (by simp) (List.forall_mem_cons.mpr ⟨by omega,cap⟩) la lb
      cases w with
      | nil => exact (ne rfl).elim
      | cons => exact big
  have branch : Shape.branch C (C ∪ (q.names ∪ Shape.pad.names)) q = true :=
    decide_eq_true ⟨up,fresh,Or.inr eq⟩
  refine ⟨.fork C q .pad,by simp,?_,rfl,by simp [Shape.names],
    .fork (w := [i]) (by omega) (by simp) (by simp) (by simp; omega) lab .pad⟩
  simp only [Shape.clean,ok,branch,Bool.true_and,decide_true,Bool.true_or]
  simp [Shape.names]

theorem branch_of_sibling (up : C ∩ q.names ⊆ q.mask)
    (fresh : (q.names \ C).Nonempty) (sub : p.names ⊆ N)
    (other : (p.names \ C).Nonempty) (apart : Disjoint (q.names \ C) (p.names \ C)) :
    Shape.branch C N q = true := by
  rw [Shape.branch,decide_eq_true_eq]
  refine ⟨up,fresh,.inl ?_⟩
  intro eq
  obtain ⟨x,hx⟩ := other
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  exact disjoint_left.mp apart (mem_sdiff.mpr ⟨eq.symm ▸ sub m,off⟩) hx

theorem fresh_iff (l : GuideTree n) :
    ((l.names ∩ A) \ (B ∩ A)).Nonempty ↔ ¬ l.names ∩ A ⊆ B := by
  constructor
  · rintro ⟨x,hx⟩ sub
    obtain ⟨m,off⟩ := mem_sdiff.mp hx
    exact off (mem_inter.mpr ⟨sub m,(mem_inter.mp m).2⟩)
  intro h
  obtain ⟨x,m,off⟩ := not_subset.mp h
  exact ⟨x,mem_sdiff.mpr ⟨m,fun i => off (mem_inter.mp i).1⟩⟩

theorem mask_lift (up : B ∩ l.names ⊆ l.bag) :
    (B ∩ A) ∩ (l.names ∩ A) ⊆ l.bag ∩ A := by
  intro x hx
  obtain ⟨b,m⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨up (mem_inter.mpr ⟨(mem_inter.mp b).1,(mem_inter.mp m).1⟩),
    (mem_inter.mp b).2⟩

theorem group_live (sym : ∀ x y, G x y = G y x) (sub : B ⊆ U) (sm : B.card ≤ k+1)
    (pl : Pruned G U A k (row l)) (live : ¬ l.names ∩ A ⊆ B)
    (off : r.names ∩ A ⊆ B) (sh : Small k r) (hr : Valid G U r)
    (al : allows G U B (row l) = true) (ar : allows G U B (row r) = true)
    (apart : l.names ∩ r.names ⊆ B) : Pruned G U A k (B,B ∪ (l.names ∪ r.names)) := by
  obtain ⟨q,_,ok,mask,names,s,lab,m⟩ := pl
  have fr : (q.names \ (B ∩ A)).Nonempty := by rw [names]; exact (fresh_iff l).mpr live
  have up : (B ∩ A) ∩ q.names ⊆ q.mask := by
    rw [names,mask]
    exact mask_lift (of_decide_eq_true al).1
  have cap := card_sdiff_add_card_inter B A
  obtain ⟨u,ne,clean,root,all,w⟩ := group_one (i := (B \ A).card) ok lab fr up (by omega)
  refine ⟨u,ne,clean,root,?_,_,w,prune_one sym (exact_choice sub sm) m sh hr off al ar apart⟩
  have hide : r.names ∩ A ⊆ B ∩ A := fun _ h => mem_inter.mpr ⟨off h,(mem_inter.mp h).2⟩
  change u.names = (B ∪ (l.names ∪ r.names)) ∩ A
  rw [all,names,union_inter_distrib_right,union_inter_distrib_right,← union_assoc,
    union_eq_left.mpr (hide.trans subset_union_left)]
  rfl

end HasseJump.Frontier.Detour.Leaf
