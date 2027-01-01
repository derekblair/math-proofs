import MathProofs.HasseJump.BagLeafComposeFork
import MathProofs.HasseJump.BagLeafWeaveFeed

/-! # Separate the local names and the two private sets at every position -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k i : ℕ} {L R U A B F D E W : Area n} {p a : Slot n} {c : Config n}
  {v : Cell n} {g h : GuideTree n}

structure World (c : Config n) (k : ℕ) (L R : Area n) : Prop where
  sym : ∀ i j, c.graph i j = c.graph j i
  cap : c.cap = k+1
  left : L ∩ c.localBag ⊆ c.first
  right : R ∩ c.localBag ⊆ c.second
  apart : L ∩ R ⊆ c.localBag
  out : c.outgoing ⊆ c.localBag

structure Side (U L B F : Area n) (i : ℕ) (g : GuideTree n) : Prop where
  sub : g.names ⊆ L
  root : g.bag ∩ U ⊆ B
  seen : g.names ∩ U ⊆ F
  cost : (g.bag \ B).card ≤ i

theorem feed_side (sym : ∀ i j, c.graph i j = c.graph j i)
    (share : L ∩ c.localBag ⊆ A) (m : Complement c A k v p a)
    (face : ∀ t ∈ p.toList, t.mask = v.bag ∩ A) (f : Feed L A k a g) :
    Side c.localBag L v.bag v.seen (load p) g := by
  have d := mem_filter.mp (supplied_choice f.1)
  have r : g.bag ∩ A ⊆ v.bag ∧ (g.bag \ A).card ≤ load p := by
    cases m.reads with
    | off =>
      refine ⟨?_,d.2.2.1⟩
      rw [d.2.1]
      exact empty_subset _
    | @on u w e =>
      have eq : load (some w) = load (some u) := by cases e <;> rfl
      refine ⟨?_,d.2.2.1.trans eq.le⟩
      rw [d.2.1,show (body (some w)).mask = u.mask from e.regions.1,face _ (by simp)]
      exact inter_subset_left
  refine ⟨f.2.2,?_,?_,(card_le_card ?_).trans r.2⟩
  · exact (subset_inter inter_subset_left
      ((inter_subset_inter (g.bag_subset_names.trans f.2.2) subset_rfl).trans share)).trans r.1
  · have sub : g.names ∩ c.localBag ⊆ g.names ∩ A :=
      subset_inter inter_subset_left ((inter_subset_inter f.2.2 subset_rfl).trans share)
    apply sub.trans
    rw [boundary f.1]
    cases a with
    | none => exact empty_subset _
    | some t =>
      obtain ⟨s,q,j⟩ := m.partner t rfl
      have b := (target_scope sym j).2.2.2.2.1
      change t.boundary ⊆ _
      rw [q.same.2.1,← b]
      exact inter_subset_left
  intro u h
  obtain ⟨z,o⟩ := mem_sdiff.mp h
  exact mem_sdiff.mpr ⟨z,fun e => o (r.1 (mem_inter.mpr ⟨z,e⟩))⟩

/-- The three sets need agree only in the direction towards the local
bag. An inactive input can omit the intersection entirely. -/
structure Zone (U L R B D E W : Area n) : Prop where
  eq : W = (D ∪ B) ∪ E
  localSub : B ⊆ U
  lsub : D ⊆ L
  rsub : E ⊆ R
  left : D ∩ U ⊆ B
  right : E ∩ U ⊆ B
  apart : L ∩ R ⊆ U

theorem Zone.localize (m : Zone U L R B D E W) : W ∩ U ⊆ B := by
  rw [m.eq,union_inter_distrib_right,union_inter_distrib_right]
  exact union_subset (union_subset m.left inter_subset_left) m.right

theorem Zone.restrict (m : Zone U L R B D E W) (a : A ⊆ U) : W ∩ A = B ∩ A :=
  Subset.antisymm (subset_inter ((inter_subset_inter subset_rfl a).trans m.localize)
    inter_subset_right) (inter_subset_inter (by rw [m.eq]; exact subset_union_right.trans
      subset_union_left) subset_rfl)

theorem Zone.cross {B' D' E' W' : Area n} (m : Zone U L R B D E W)
    (j : Zone U L R B' D' E' W') (b : B ∩ B' ⊆ F) (d : D ∩ D' ⊆ F)
    (e : E ∩ E' ⊆ F) : W ∩ W' ⊆ F := by
  intro x h
  obtain ⟨p,q⟩ := mem_inter.mp h
  by_cases u : x ∈ U
  · exact b (mem_inter.mpr ⟨m.localize (mem_inter.mpr ⟨p,u⟩),j.localize (mem_inter.mpr ⟨q,u⟩)⟩)
  rw [m.eq] at p
  rw [j.eq] at q
  have a : x ∈ D ∨ x ∈ E := (mem_union.mp p).imp_left fun v =>
    (mem_union.mp v).resolve_right (fun z => u (m.localSub z))
  have r : x ∈ D' ∨ x ∈ E' := (mem_union.mp q).imp_left fun v =>
    (mem_union.mp v).resolve_right (fun z => u (j.localSub z))
  rcases a with l|l <;> rcases r with t|t
  · exact d (mem_inter.mpr ⟨l,t⟩)
  · exact (u (m.apart (mem_inter.mpr ⟨m.lsub l,j.rsub t⟩))).elim
  · exact (u (m.apart (mem_inter.mpr ⟨j.lsub t,m.rsub l⟩))).elim
  exact e (mem_inter.mpr ⟨l,t⟩)

structure Frame (c : Config n) (L R : Area n) (v : Cell n) (g h : GuideTree n) : Prop where
  bag : v.bag ⊆ c.localBag
  seen : v.seen ⊆ c.localBag
  left : Side c.localBag L v.bag v.seen (load v.fst) g
  right : Side c.localBag R v.bag v.seen (load v.snd) h

theorem Frame.root (m : Frame c L R v g h) (w : World c k L R) :
    Zone c.localBag L R v.bag g.bag h.bag (combined v g h) :=
  ⟨rfl,m.bag,g.bag_subset_names.trans m.left.sub,h.bag_subset_names.trans m.right.sub,
    m.left.root,m.right.root,w.apart⟩

theorem Frame.choice (m : Frame c L R v g h) (w : World c k L R) (ch : Charges c v) :
    combined v g h ∈ choices ((L ∪ c.localBag) ∪ R) c.outgoing k
      (v.bag ∩ c.outgoing) (amountOut c v) := by
  have sub (S : Area n) : combined v g h \ S ⊆
      ((v.bag \ S) ∪ (g.bag \ v.bag)) ∪ (h.bag \ v.bag) := by
    intro u hu
    simp only [combined,mem_sdiff,mem_union] at hu ⊢
    tauto
  have cost (S : Area n) := (card_le_card (sub S)).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl m.left.cost)) m.right.cost))
  have r := m.root w
  have lim := cost ∅
  rw [sdiff_empty,sdiff_empty] at lim
  exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union
    (union_subset_union r.lsub m.bag) r.rsub),r.restrict w.out,
    (cost _).trans (le_roundUp _ _ _),lim.trans (ch.fit.trans w.cap.le)⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
