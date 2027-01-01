import MathProofs.HasseJump.BagLeafGroup

/-! # Normalization of an arbitrary binary candidate

Read a pruned, grouped shape and actual loads from a linked witness. The
proof works for partial rows. The root bag and union survive every pruning,
so the parent can keep its former transition unchanged.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {g l r : GuideTree n}

theorem group_pair (sym : ∀ x y, G x y = G y x)
    (h : Valid G U (.fork B l r)) (sm : B.card ≤ k+1)
    (pl : Pruned G U A k (row l)) (pr : Pruned G U A k (row r))
    (left : ¬ l.names ∩ A ⊆ B) (right : ¬ r.names ∩ A ⊆ B) :
    Pruned G U A k (row (.fork B l r)) := by
  obtain ⟨q,_,ql,ml,nl,s,sl,a⟩ := pl
  obtain ⟨p,_,qr,mr,nr,t,sr,b⟩ := pr
  obtain ⟨sub,_,_,al,ar,both⟩ := (valid_fork sym).mp h
  let C := B ∩ A
  let N := C ∪ (q.names ∪ p.names)
  have fl : (q.names \ C).Nonempty := by rw [nl]; exact (fresh_iff l).mpr left
  have fr : (p.names \ C).Nonempty := by rw [nr]; exact (fresh_iff r).mpr right
  have ul : C ∩ q.names ⊆ q.mask := by
    rw [ml,nl]
    exact mask_lift (of_decide_eq_true al).1
  have ur : C ∩ p.names ⊆ p.mask := by
    rw [mr,nr]
    exact mask_lift (of_decide_eq_true ar).1
  have apart : Disjoint (q.names \ C) (p.names \ C) := by
    rw [nl,nr]
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨m,off⟩ := mem_sdiff.mp hx
    exact off (mem_inter.mpr ⟨both (mem_inter.mpr ⟨(mem_inter.mp m).1,
      (mem_inter.mp (mem_sdiff.mp hy).1).1⟩),(mem_inter.mp m).2⟩)
  have bl : Shape.branch C N q = true := branch_of_sibling ul fl
    (fun _ m => mem_union_right _ (mem_union_right _ m)) fr apart
  have br : Shape.branch C N p = true := branch_of_sibling ur fr
    (fun _ m => mem_union_right _ (mem_union_left _ m)) fl apart.symm
  have cap := card_sdiff_add_card_inter B A
  refine ⟨.fork C q p,by simp,?_,rfl,?_,segment C s t [(B \ A).card],
    .fork (by unfold C; omega) (by simp) (by simp) (by unfold C; simp; omega) sl sr,
    raw_join (exact_choice sub sm) a b (h.children sym).2.2⟩
  · change (q.clean && p.clean && Shape.branch C N q &&
      (decide (p = .pad) || Shape.branch C N p) && decide (Disjoint (q.names \ C) (p.names \ C))) = true
    simp [ql,qr,bl,br,apart]
  change C ∪ (q.names ∪ p.names) = (B ∪ (l.names ∪ r.names)) ∩ A
  rw [nl,nr,union_inter_distrib_right,union_inter_distrib_right]
  rfl

theorem normalize (sym : ∀ x y, G x y = G y x)
    (sm : Small k g) (h : Valid G U g) : Pruned G U A k (row g) := by
  induction g with
  | tip B => exact prune_tip sym sm h inter_subset_left
  | fork B l r il ir =>
    obtain ⟨small,sl,sr⟩ := small_fork.mp sm
    obtain ⟨sub,hl,hr,al,ar,both⟩ := (valid_fork sym).mp h
    by_cases left : l.names ∩ A ⊆ B
    · by_cases right : r.names ∩ A ⊆ B
      · refine prune_tip sym sm h ?_
        rw [GuideTree.names,union_inter_distrib_right,union_inter_distrib_right]
        exact union_subset inter_subset_left (union_subset left right)
      have only := group_live sym sub small (ir sr hr) right left sl hl ar al
        (by rw [inter_comm]; exact both)
      rw [union_comm r.names l.names] at only
      exact only
    by_cases right : r.names ∩ A ⊆ B
    · exact group_live sym sub small (il sl hl) left right sr hr al ar both
    exact group_pair sym h small (il sl hl) (ir sr hr) left right

end HasseJump.Frontier.Detour.Leaf
