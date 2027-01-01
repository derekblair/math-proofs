import MathProofs.HasseJump.BagLeafAdhesionWidths
import MathProofs.HasseJump.BagGuideQuery

/-! # A pair forced into a common bag at a given width

Root a candidate decomposition at a bag containing x. On the way to
y, the first edge losing x gives a shore of capacity at most k, unless
a bag has already contained both. This uses the actual split network
with the two terminals protected, including when k is zero.
-/

namespace HasseJump.Frontier.Detour.Leaf.Improve
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {x y : Fin n} {P : Area n}
  {g : GuideTree n}

def trial (G : Fin n → Fin n → Bool) (k : ℕ) (x y : Fin n) :=
  Flow.run Guide.source Guide.sink (k+1) (Guide.network G univ {x,y} k ∅ {y})

def forcedPair (G : Fin n → Fin n → Bool) (k : ℕ) (x y : Fin n) :=
  (trial G k x y).1.isNone

theorem trial_cost : (trial G k x y).2.2 ≤ (k+1) * scanBound n k := by
  apply (Flow.run_cost Guide.source Guide.sink (k+1) _).trans
  rw [card_port,scanBound]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.succ_le_succ (Guide.network_length _ _ _ _ _ _)))

theorem boundary_cut (edges : g.Inside G P) (cap : P.card ≤ k+1) (xp : x ∈ P)
    (out : x ∉ g.names) (hy : y ∈ g.names) (yp : y ∉ P) : forcedPair G k x y = false := by
  have size : (g.names \ (g.names \ P)).card ≤ k := by
    have sub : g.names \ (g.names \ P) ⊆ P.erase x := by
      intro v m
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      refine mem_erase.mpr ⟨fun e => out (e ▸ i),?_⟩
      by_contra h
      exact j (mem_sdiff.mpr ⟨i,h⟩)
    have := card_erase_add_one xp
    exact (card_le_card sub).trans (by omega)
  have shore : Shore G univ {x,y} k ∅ {y} g.names (g.names \ P) := by
    refine ⟨by simp,by simp,singleton_subset_iff.mpr hy,?_,?_,?_,by simpa using size⟩
    · refine disjoint_left.mpr fun v m h => ?_
      obtain ⟨i,j⟩ := mem_sdiff.mp m
      rcases mem_insert.mp i with rfl | q
      · exact out (mem_sdiff.mp h).1
      exact j (mem_union_right _ q)
    · intro a ma b _ e
      obtain ⟨C,h,_,hit⟩ := edges a ma b e
      exact GuideTree.subset_names_of_bag h hit
    refine disjoint_left.mpr fun v m h => ?_
    rcases mem_insert.mp m with rfl | q
    · exact out (mem_sdiff.mp h).1
    rw [mem_singleton.mp q] at h
    exact (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨hy,yp⟩)
  obtain ⟨T,a,b,c⟩ := shore.network_cut
  have res := (Flow.run_spec Guide.source Guide.sink (k+1) (Guide.network G univ {x,y} k ∅ {y})).1
  unfold forcedPair trial
  cases e : (Flow.run Guide.source Guide.sink (k+1) (Guide.network G univ {x,y} k ∅ {y})).1 with
  | some => rfl
  | none =>
    rw [e] at res
    obtain ⟨_,bound⟩ := res
    have low := bound T a b
    rw [c] at low
    omega

theorem descend (link : g.Linked) (small : Small k g) (edges : g.Inside G P)
    (up : P ∩ g.names ⊆ g.bag) (cap : P.card ≤ k+1) (xp : x ∈ P)
    (hy : y ∈ g.names) (yp : y ∉ P) (hit : forcedPair G k x y = true) :
    ∃ W ∈ g.bags, x ∈ W ∧ y ∈ W := by
  induction g generalizing P with
  | tip B =>
    by_cases a : x ∈ (GuideTree.tip B).names
    · exact ⟨B,mem_singleton_self _,a,hy⟩
    exact (Bool.false_ne_true ((boundary_cut edges cap xp a hy yp).symm.trans hit)).elim
  | fork B l r il ir =>
    have xb : x ∈ B := by
      by_contra off
      have h : x ∉ (GuideTree.fork B l r).names := fun m => off (up (mem_inter.mpr ⟨xp,m⟩))
      exact Bool.false_ne_true ((boundary_cut edges cap xp h hy yp).symm.trans hit)
    obtain ⟨ll,lr,ul,ur,meet⟩ := link
    obtain ⟨size,sl,sr⟩ := small_fork.mp small
    by_cases yb : y ∈ B
    · exact ⟨B,mem_insert_self _ _,xb,yb⟩
    rcases mem_union.mp ((mem_union.mp hy).resolve_left yb) with a | a
    · obtain ⟨W,m,c⟩ := il ll sl (edges.child (r := r) rfl rfl up meet) ul size xb a yb
      exact ⟨W,mem_insert_of_mem (mem_union_left _ m),c⟩
    have er : r.Inside G B := edges.child (r := l)
      (by rw [GuideTree.names,union_comm l.names])
      (by rw [GuideTree.bags,union_comm l.bags]) up (by rw [inter_comm]; exact meet)
    obtain ⟨W,m,c⟩ := ir lr sr er ur size xb a yb
    exact ⟨W,mem_insert_of_mem (mem_union_right _ m),c⟩

theorem forcedPair_host (link : g.Linked) (all : g.names = univ) (edges : g.Covers G)
    (small : Small k g) (hit : forcedPair G k x y = true) :
    ∃ W ∈ g.bags, x ∈ W ∧ y ∈ W := by
  obtain ⟨p,t,h,m⟩ := GuideTree.occurs (g := g) (x := x) (by rw [all]; exact mem_univ _)
  have row := GuideTree.at_bags g p t h (root_mem_bags t)
  by_cases same : y ∈ t.bag
  · exact ⟨_,row,m,same⟩
  obtain ⟨a,b,_,l,names,c,bags,_⟩ := Select.Fatness.reroot link all edges row
  let d := GuideTree.fork t.bag a b
  have old : d.bags = g.bags ∪ {∅} := by
    rw [show d.bags = insert t.bag (a.bags ∪ b.bags) from rfl,bags,
      insert_eq_of_mem (mem_union_left _ row)]
  have sm : Small k d := by
    intro W mw
    rw [old] at mw
    rcases mem_union.mp mw with q | q
    · exact small W q
    rw [mem_singleton.mp q,card_empty]
    exact Nat.zero_le _
  have ins : d.Inside G t.bag :=
    fun u hu v e => c u (mem_sdiff.mp hu).1 v (by rw [names]; exact mem_univ _) e
  have hy : y ∈ d.names := by change y ∈ (GuideTree.fork t.bag a b).names; rw [names]; exact mem_univ _
  obtain ⟨W,hW,i,j⟩ := descend l sm ins inter_subset_left (small _ row) m hy same hit
  change W ∈ d.bags at hW
  rw [old] at hW
  rcases mem_union.mp hW with yes | empty
  · exact ⟨W,yes,i,j⟩
  rw [mem_singleton.mp empty] at i
  exact (notMem_empty _ i).elim

end HasseJump.Frontier.Detour.Leaf.Improve
