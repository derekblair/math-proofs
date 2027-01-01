import MathProofs.HasseJump.BagLeafSmallRoot
import MathProofs.HasseJump.BagSelectCertified

/-! # Keeping the tree of the first success

The last width trial need not be repeated. Only the subsets of its
actual bags are handed to the existing short-tape extraction.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Guide Detour.Leaf
open Transfer.Traversal (Solution)

variable {n k w i : ℕ} {P : Poset} {g : GuideTree P.code.N}

def firstTree (test : ℕ → Option (GuideTree n)) : ℕ → ℕ → ℕ × GuideTree n
  | 0, a => (a,(test a).getD (.tip ∅))
  | j+1, a =>
    match test a with
    | some t => (a,t)
    | none => firstTree test j (a+1)

theorem firstTree_eq {test : ℕ → Option (GuideTree n)} {t : GuideTree n}
    (miss : ∀ a < w, test a = none) (hit : test w = some t) (lo : i ≤ w)
    (hi : w ≤ i+k) : firstTree test k i = (w,t) := by
  induction k generalizing i with
  | zero =>
    have e : i = w := by omega
    rw [firstTree,e,hit]
    rfl
  | succ k ih =>
    rw [firstTree]
    rcases lo.eq_or_lt with rfl | lt
    · rw [hit]
    rw [miss _ lt]
    exact ih lt (by omega)

def treeRows (P : Poset) (g : GuideTree P.code.N) : Directory :=
  ((insert ∅ (g.bags.biUnion Finset.powerset)).image (Slices.names P)).sort (· ≤ ·)

theorem bag_count (h : GuideTree n) : h.bags.card ≤ 2 * forks h + 1 := by
  induction h with
  | tip B => simp [GuideTree.bags,forks]
  | fork B l r il ir =>
    rw [GuideTree.bags,forks]
    have := card_union_le l.bags r.bags
    exact (card_insert_le _ _).trans (by omega)

theorem treeRows_length (small : Small k g) :
    (treeRows P g).length ≤ (2 * forks g + 1) * 2^(k+1) + 1 := by
  rw [treeRows,Finset.length_sort]
  refine card_image_le.trans ((card_insert_le _ _).trans (Nat.succ_le_succ ?_))
  refine (card_biUnion_le_card_mul _ _ (2^(k+1)) ?_).trans
    (Nat.mul_le_mul_right _ (bag_count g))
  intro B m
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide) (small B m)

theorem treeRows_cover {T : Decomposition (HasseAdj P.code.rel) k}
    (bags : ∀ a, T.bag a ∈ g.bags) : Covers T (treeRows P g) := by
  have add (X) (h : X ∈ insert ∅ (g.bags.biUnion Finset.powerset)) :
      Slices.names P X ∈ treeRows P g := by
    rw [treeRows,Finset.mem_sort]
    exact mem_image.mpr ⟨X,h,rfl⟩
  exact ⟨add _ (mem_insert_self _ _),fun a X sub =>
    add X (mem_insert_of_mem (mem_biUnion.mpr ⟨_,bags a,mem_powerset.mpr sub⟩))⟩

theorem treeRows_both (link : g.Linked) (all : g.names = univ) (edges : g.Covers (graph P))
    (small : Small k g) (best : k = treewidth (HasseAdj P.code.rel)) :
    Both P (report P (treeRows P g) k) := by
  obtain ⟨T,bags⟩ := GuideTree.decomposition (fun x y => (graph_iff P x y).mpr)
    link all edges small
  obtain ⟨ok,len⟩ := checked (treeRows_cover (P := P) (T := T) bags) best
    Incidence.Coded.Review.exhaustive_ok
  obtain ⟨yes,optimal⟩ := (Incidence.Coded.Review.dominates_iff P _
    Incidence.Coded.Review.exhaustive_ok).mp ok
  exact ⟨yes,optimal,len⟩

end HasseJump.Frontier.Exact.Corridor
