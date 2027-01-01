import MathProofs.HasseJump.BagLeafNormalize
import MathProofs.HasseJump.BagLeafWeaveProfile

/-! # Keeping the exact retained target in leaf normalization

Strengthen the row argument of BagLeafNormalize. The labels here must
be the ones projected from this particular tree, before shortening.
The realizing tree may still change when the catalogue is read.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B : Area n}
  {g l r : GuideTree n} {s t : Target n}

def LabelledAt (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ)
    (v : Row n) (s : Target n) :=
  ∃ q : Shape n, q ≠ .pad ∧ q.clean = true ∧ q.mask = v.1 ∩ A ∧ q.names = v.2 ∩ A ∧
    Labels k false q s ∧ v ∈ Leaf.raw G U A k s

theorem labelled_tip (sym : ∀ x y, G x y = G y x) (sm : Small k g) (h : Valid G U g)
    (off : g.names ∩ A ⊆ g.bag) : LabelledAt G U A k (row g) (.tip (g.bag ∩ A) (g.bag \ A).card) := by
  have small := sm g.bag (by cases g <;> simp [GuideTree.bag,GuideTree.bags])
  have eq : g.bag ∩ A = g.names ∩ A :=
    Subset.antisymm (inter_subset_inter g.bag_subset_names subset_rfl)
      (fun _ hx => mem_inter.mpr ⟨off hx,(mem_inter.mp hx).2⟩)
  have cap := card_sdiff_add_card_inter g.bag A
  refine ⟨.tip (g.bag ∩ A),by simp,rfl,rfl,eq,.tip (i := (g.bag \ A).card) (by omega),?_⟩
  refine raw_graft sym (raw_tip (g.bag_subset_names.trans h.1) small) sm h off ?_
  have can := (child_valid h.1 h.2.1 inter_subset_left h.2.2).2
  have stay : allows G U g.bag (g.bag,g.bag) = true := by simp [allows]
  rw [combine,ite_eq_left ⟨stay,can,inter_subset_left⟩]
  simp [row,union_eq_right.mpr g.bag_subset_names]

theorem labelled_live (sym : ∀ x y, G x y = G y x) (sub : B ⊆ U) (sm : B.card ≤ k+1)
    (pl : LabelledAt G U A k (row l) s) (live : ¬ l.names ∩ A ⊆ B)
    (off : r.names ∩ A ⊆ B) (sh : Small k r) (hr : Valid G U r)
    (al : allows G U B (row l) = true) (ar : allows G U B (row r) = true)
    (apart : l.names ∩ r.names ⊆ B) : LabelledAt G U A k (B,B ∪ (l.names ∪ r.names))
      (.fork (B ∩ A) (B \ A).card s (.tip ∅ 0)) := by
  obtain ⟨q,_,ok,mask,names,lab,m⟩ := pl
  have fr : (q.names \ (B ∩ A)).Nonempty := by rw [names]; exact (fresh_iff l).mpr live
  have up : (B ∩ A) ∩ q.names ⊆ q.mask := by
    rw [names,mask]
    exact mask_lift (of_decide_eq_true al).1
  have cap := card_sdiff_add_card_inter B A
  obtain ⟨u,ne,clean,root,all,w⟩ := group_one (i := (B \ A).card) ok lab fr up (by omega)
  refine ⟨u,ne,clean,root,?_,w,prune_one sym (exact_choice sub sm) m sh hr off al ar apart⟩
  have hide : r.names ∩ A ⊆ B ∩ A := fun _ h => mem_inter.mpr ⟨off h,(mem_inter.mp h).2⟩
  change u.names = (B ∪ (l.names ∪ r.names)) ∩ A
  rw [all,names,union_inter_distrib_right,union_inter_distrib_right,← union_assoc,
    union_eq_left.mpr (hide.trans subset_union_left)]
  rfl

theorem labelled_pair (sym : ∀ x y, G x y = G y x)
    (h : Valid G U (.fork B l r)) (sm : B.card ≤ k+1)
    (pl : LabelledAt G U A k (row l) s) (pr : LabelledAt G U A k (row r) t)
    (left : ¬ l.names ∩ A ⊆ B) (right : ¬ r.names ∩ A ⊆ B) :
    LabelledAt G U A k (row (.fork B l r)) (.fork (B ∩ A) (B \ A).card s t) := by
  obtain ⟨q,_,ql,ml,nl,sl,a⟩ := pl
  obtain ⟨p,_,qr,mr,nr,sr,b⟩ := pr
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
  refine ⟨.fork C q p,by simp,?_,rfl,?_,
    .fork (w := [(B \ A).card]) (by unfold C; omega) (by simp) (by simp) (by unfold C; simp; omega) sl sr,
    raw_join (exact_choice sub sm) a b (h.children sym).2.2⟩
  · change (q.clean && p.clean && Shape.branch C N q &&
      (decide (p = .pad) || Shape.branch C N p) && decide (Disjoint (q.names \ C) (p.names \ C))) = true
    simp [ql,qr,bl,br,apart]
  change C ∪ (q.names ∪ p.names) = (B ∪ (l.names ∪ r.names)) ∩ A
  rw [nl,nr,union_inter_distrib_right,union_inter_distrib_right]
  rfl

theorem labelled (sym : ∀ x y, G x y = G y x) (sm : Small k g) (h : Valid G U g) :
    LabelledAt G U A k (row g) (profile A (fun W => (W \ A).card) g) := by
  induction g with
  | tip => exact labelled_tip sym sm h inter_subset_left
  | fork B l r il ir =>
    obtain ⟨small,sl,sr⟩ := small_fork.mp sm
    obtain ⟨sub,hl,hr,al,ar,both⟩ := (valid_fork sym).mp h
    rw [profile]
    by_cases left : l.names ∩ A ⊆ B
    · by_cases right : r.names ∩ A ⊆ B
      · simp only [pruneAt,left,right,ite_true,expandAt]
        refine labelled_tip sym sm h ?_
        rw [GuideTree.names,union_inter_distrib_right,union_inter_distrib_right]
        exact union_subset inter_subset_left (union_subset left right)
      have only := labelled_live sym sub small (ir sr hr) right left sl hl ar al
        (by rw [inter_comm]; exact both)
      rw [union_comm r.names l.names] at only
      simp only [pruneAt,ite_eq_left left,ite_eq_right right,expandAt]
      exact only
    by_cases right : r.names ∩ A ⊆ B
    · simp only [pruneAt,ite_eq_right left,ite_eq_left right,expandAt]
      exact labelled_live sym sub small (il sl hl) left right sr hr al ar both
    simp only [pruneAt,ite_eq_right left,ite_eq_right right,expandAt]
    exact labelled_pair sym h small (il sl hl) (ir sr hr) left right

theorem exact_offer (sym : ∀ x y, G x y = G y x) (sub : A ⊆ U)
    (link : g.Linked) (all : g.names = U) (edges : g.Covers G) (sm : Small k g) :
    ∃ q s, (q,s) ∈ catalogue G U A k ∧ g.bag ∈ Leaf.roots G U A k s ∧
      Raises s (profile A (fun W => (W \ A).card) g) := by
  have v : Valid G U g := by
    refine ⟨all.le,link,?_⟩
    intro x hx y e
    obtain ⟨_,hy,hit⟩ := induced_iff.mp e
    exact edges x (mem_sdiff.mp hx).1 y (all.symm ▸ hy) hit
  obtain ⟨p,ne,ok,_,names,lab,m⟩ := labelled (A := A) sym sm v
  have eq : p.names = A := by
    change p.names = g.names ∩ A at names
    rw [names,all,inter_eq_right.mpr sub]
  have hit : g.bag ∈ Leaf.roots G U A k (profile A (fun W => (W \ A).card) g) :=
    mem_image.mpr ⟨row g,mem_filter.mpr ⟨(Expansion.refl _).full sym m,all⟩,rfl⟩
  obtain ⟨t,mem,le,same⟩ := catalogue_complete sym ne eq ok lab hit
  exact ⟨p,t,mem,same.symm ▸ hit,le⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Weave
