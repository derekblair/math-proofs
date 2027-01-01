import MathProofs.HasseJump.BagSelectPositions
import MathProofs.HasseJump.BagSelectLex
import MathProofs.HasseJump.BagSelectFromSchedule

/-! # A decomposition passing the open-side test at every bag

Expose an offending occurrence and compare the two copies with the tree
before rerooting. The new root and its original child both shrink. The
extra joining bag is small as well. Thus only positions below the extra
root enter the comparison, and they include a strict decrease.
-/

namespace HasseJump.Frontier.Detour.Select.Fatness
open Finset Guide GuideTree

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {g a b : GuideTree n} {D X W : Area n}

def Feasible (G : Fin n → Fin n → Bool) (k : ℕ) (g : GuideTree n) : Prop :=
  g.Linked ∧ g.names = univ ∧ g.Covers G ∧ ∀ U ∈ g.bags, U.card ≤ k+1

theorem copy_small (small : ∀ U ∈ g.bags, U.card ≤ k+1)
    (le : ∀ q u, g.at q = some u → (copy D X u).bag.card ≤ u.bag.card) :
    ∀ U ∈ (copy D X g).bags, U.card ≤ k+1 := by
  intro U m
  obtain ⟨q,v,pos,eq⟩ := position_of_bag m
  rw [copy_at] at pos
  cases h : g.at q with
  | none => simp [h] at pos
  | some u =>
    rw [h, Option.map_some] at pos
    rw [← eq, ← Option.some.inj pos]
    exact (le q u h).trans (small _ (bag_at h))

theorem copy_child_le (D X : Area n) (root : a.bag = W) :
    (copy D X a).bag.card ≤ (copy D X (fork W a b)).bag.card := by
  rw [copy_bag, copy_bag, root, GuideTree.bag, GuideTree.names]
  apply card_le_card
  exact union_subset_union (subset_refl _) (inter_subset_inter
    (fun _ h => mem_union_right _ (mem_union_left _ h)) (subset_refl _))

/-- At an arbitrary deficient occurrence we can improve the profile
strictly, keeping the same bag bound. -/
theorem improve (sym : ∀ x y, G x y = G y x) (ok : Feasible G k g)
    (m : W ∈ g.bags) (bad : ¬ OpenLinked G W) :
    ∃ h, Feasible G k h ∧ ∃ i ≥ W.card, tally i h < tally i g ∧
      ∀ j > i, tally j h = tally j g := by
  obtain ⟨links,all,edges,small⟩ := ok
  obtain ⟨a,b,root,ln,full,cov,bags,counts⟩ := reroot links all edges m
  let t := fork W a b
  obtain ⟨D,X,connected,whole,cover,cut,left,right,bounds⟩ :=
    split_root (g := t) sym ln full cov bad
  change X.card < W.card at cut
  change (copy D X t).bag.card < W.card at left
  change (copy Dᶜ X t).bag.card < W.card at right
  have fit : ∀ U ∈ t.bags, U.card ≤ k+1 := by
    intro U h
    rcases mem_insert.mp h with rfl | h
    · exact small _ m
    rw [bags] at h
    rcases mem_union.mp h with mem | emp
    · exact small _ mem
    simp [mem_singleton.mp emp]
  refine ⟨joined D X t, ⟨connected,whole,cover,?_⟩,?_⟩
  · intro U h
    rcases mem_insert.mp h with rfl | h
    · exact cut.le.trans (small _ m)
    rcases mem_union.mp h with l | r
    · exact copy_small fit (fun q u p => (bounds q u p).1) U l
    exact copy_small fit (fun q u p => (bounds q u p).2.1) U r
  have dec : ∃ i ≥ W.card,
      count (below a b) (sizeAt (copy D X t)) i + count (below a b) (sizeAt (copy Dᶜ X t)) i <
        count (below a b) (sizeAt t) i ∧
      ∀ j > i, count (below a b) (sizeAt (copy D X t)) j +
        count (below a b) (sizeAt (copy Dᶜ X t)) j = count (below a b) (sizeAt t) j := by
    apply descent
    · intro q h
      obtain ⟨u,p⟩ := mem_positions.mp (below_mem W h)
      rw [sizeAt_copy _ _ p, sizeAt_copy _ _ p, sizeAt_eq p]
      exact bounds q u p
    have p : t.at [false] = some a := by simp [t]
    refine ⟨[false], mem_union_left _ (mem_image.mpr
      ⟨[],mem_positions.mpr ⟨a,at_nil a⟩,rfl⟩),?_⟩
    rw [sizeAt_eq p, sizeAt_copy _ _ p, sizeAt_copy _ _ p, root]
    exact ⟨rfl,(copy_child_le D X root).trans_lt left,(copy_child_le Dᶜ X root).trans_lt right⟩
  have old (j) (hi : W.card ≤ j) : count (below a b) (sizeAt t) j = tally j g :=
    (below_tally W a b j).trans (counts j (by omega))
  have new (j) (hi : W.card ≤ j) : tally j (joined D X t) =
      count (below a b) (sizeAt (copy D X t)) j + count (below a b) (sizeAt (copy Dᶜ X t)) j := by
    rw [joined, tally, ite_eq_right (ne_of_lt (cut.trans_le hi)), zero_add,
      copy_tally D X j (left.trans_le hi), copy_tally Dᶜ X j (right.trans_le hi)]
  obtain ⟨i,hi,drop,same⟩ := dec
  refine ⟨i,hi,?_,?_⟩
  · rw [new i hi, ← old i hi]
    exact drop
  intro j gt
  rw [new j (by omega), ← old j (by omega)]
  exact same j gt

theorem all_openLinked (sym : ∀ x y, G x y = G y x) (seed : ∃ g, Feasible G k g) :
    ∃ g, Feasible G k g ∧ ∀ W ∈ g.bags, OpenLinked G W := by
  obtain ⟨g,ok,least⟩ := minimal_counts (fun t j => tally j t) n seed
  refine ⟨g,ok,?_⟩
  intro W m
  by_contra bad
  obtain ⟨h,fit,i,_,drop,same⟩ := improve sym ok m bad
  have bound : i ≤ n := by
    by_contra! big
    rw [tally_vanish i big g] at drop
    omega
  exact (Nat.not_le.mpr drop) (least h fit i bound same)

/-- The global linked-bag lemma for the original forest representation.
The input graph and the relation in the width parameter agree edge for edge. -/
theorem linked_decomposition {H : Fin n → Fin n → Prop} (sym : ∀ x y, G x y = G y x)
    (eq : ∀ x y, G x y = true ↔ H x y) (width : TreewidthLE H k) :
    ∃ T : Decomposition H k, ∀ i, OpenLinked G (T.bag i) := by
  obtain ⟨g,⟨link,all,edges,small⟩,good⟩ := all_openLinked (k := k) sym
    (from_treewidth (fun x y => (eq x y).mp) width)
  obtain ⟨T,h⟩ := decomposition (fun x y => (eq x y).mpr) link all edges small
  exact ⟨T,fun i => good _ (h i)⟩

end HasseJump.Frontier.Detour.Select.Fatness
