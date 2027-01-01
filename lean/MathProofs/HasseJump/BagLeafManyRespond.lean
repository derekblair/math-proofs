import MathProofs.HasseJump.BagLeafManyPosition

/-! # Completeness of a local scan with any finite family of inputs -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

open Select

variable {m n : ℕ} {c : Scan m n} {g l r : GuideTree n} {W : Area n}
  {p : Fin m → Slot n}

theorem project_pair (sym : ∀ i j, c.graph i j = c.graph j i)
    (valid : Leaf.Valid c.graph univ (.fork W l r))
    (fit : FitsAt c (W ∩ c.site.area) ((GuideTree.fork W l r).names ∩ c.site.area)
      p (load (some (outgoing c (.fork W l r)))))
    (il : Answers c l) (ir : Answers c r)
    (ma : ∀ i, Matches (p i) (incoming c (.fork W l r) i))
    (stop : ∀ i, ¬ Extra (p i) (incoming c (.fork W l r) i)) :
    Result c (W ∩ c.site.area) ((GuideTree.fork W l r).names ∩ c.site.area)
      p (outgoing c (.fork W l r)) := by
  obtain ⟨_,_,_,al,ar,both⟩ := (valid_fork sym).mp valid
  have pass (i) : Next (p i) (pruneAt (c.site.adh i) W l.names (incoming c l i))
      (pruneAt (c.site.adh i) W r.names (incoming c r i)) :=
    (Weave.advance (ma i) (tail_ok (profile_padded _ _ _))).resolve_left (stop i)
  unfold Next at pass
  choose a b steps using pass
  have hl : W ∩ l.names ⊆ l.bag := (of_decide_eq_true al).1
  have hr : W ∩ r.names ⊆ r.bag := (of_decide_eq_true ar).1
  obtain ⟨x,hx,xb,xf,xs,xp⟩ := il a fun i => (match_child hl (steps i).1).1
  obtain ⟨y,hy,yb,yf,ys,yp⟩ := ir b fun i => (match_child hr (steps i).2.1).1
  have sx := sends c (W ∩ c.site.area) xp
  have sy := sends c (W ∩ c.site.area) yp
  rw [xf,restrict_prune (g := l) c.site.sub] at sx
  rw [yf,restrict_prune (g := r) c.site.sub] at sy
  refine joint_step (profile_padded _ _ _)
    ((profile_top _ _ _).1.trans (restrict_mask _ c.site.sub).symm) fit
    inter_subset_right inter_subset_right ?_ ?_ ?_ ?_ ?_ hx.1 hy.1 (hx.2.two hy.2) sx sy ?_
  · rw [xf,yf,GuideTree.names,union_inter_distrib_right,union_inter_distrib_right]
  · rw [xb,xf]; exact restrict_allow _ al
  · rw [yb,yf]; exact restrict_allow _ ar
  · rw [xf,yf]
    intro u h
    obtain ⟨p,q⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨both (mem_inter.mpr ⟨(mem_inter.mp p).1,(mem_inter.mp q).1⟩),
      (mem_inter.mp p).2⟩
  · rw [xs,ys]; exact fun i => (steps i).2.2
  rw [outgoing,targetAt,(profile_top _ _ _).1,(profile_top _ _ _).2]
  exact .refl _

theorem answers (sym : ∀ i j, c.graph i j = c.graph j i) (prices : Priced c)
    (valid : Leaf.Valid c.graph univ g) (good : ∀ W ∈ g.bags, OpenLinked c.graph W)
    (size : Small c.k g) : Answers c g := by
  induction g with
  | tip W =>
    intro p ma
    have fit := pays (g := .tip W) prices (good W (mem_singleton_self _)) (size W (mem_singleton_self _)) ma
    refine joint_step (profile_padded _ _ _) (restrict_mask W c.site.sub).symm fit
      inter_subset_right inter_subset_right (by simp [zero,GuideTree.names,GuideTree.bag])
      (by simp [zero,allows]) (by simp [zero,allows]) (by simp [zero])
      (fun i => stop_matches (ma i)) (zero_packed c) (zero_packed c) (start _ _)
      (sent_zero _ _) (sent_zero _ _) (.refl _)
  | fork W l r il ir =>
    obtain ⟨_,vl,vr,_⟩ := (valid_fork sym).mp valid
    obtain ⟨small,sl,sr⟩ := small_fork.mp size
    have rl := il vl (fun _ m => good _ (mem_insert_of_mem (mem_union_left _ m))) sl
    have rr := ir vr (fun _ m => good _ (mem_insert_of_mem (mem_union_right _ m))) sr
    have fit := fun {p : Fin m → Slot n} (ma : ∀ i, Matches (p i) (incoming c (.fork W l r) i)) =>
      pays (g := .fork W l r) prices (good W (mem_insert_self _ _)) small ma
    intro p ma
    refine align_all (incoming c (.fork W l r)) (fun q => Result c (W ∩ c.site.area)
      ((GuideTree.fork W l r).names ∩ c.site.area) q (outgoing c (.fork W l r))) ?_ ?_ ma
    · exact fun _ _ a co ih => repeat_position valid (fit a) co ih
    exact fun _ a stop => project_pair sym valid (fit a) rl rr a stop

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
