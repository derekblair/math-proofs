import MathProofs.HasseJump.BagLeafJoint
import MathProofs.HasseJump.BagLeafWeaveComplete
import MathProofs.HasseJump.BagLeafManyComplete

/-! # The first successful profile trial supplies both optima -/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Guide Detour.Leaf Detour.Leaf.Port
open Transfer.Traversal (Solution)

variable {P : Poset} {d : GuideTree P.code.N} {r : Many.Rose P.code.N}

def fromTrials (P : Poset) (test : ℕ → Option (GuideTree P.code.N)) : Solution :=
  let ans := firstTree test P.code.N 0
  report P (treeRows P ans.2) ans.1

theorem fromTrials_both (test : ℕ → Option (GuideTree P.code.N))
    (exactly : ∀ k, (test k).isSome = true ↔ TreewidthLE (fun x y => graph P x y = true) k)
    (read : ∀ k t, test k = some t → Interior.Whole (graph P) univ k t) :
    Both P (fromTrials P test) := by
  let w := treewidth (HasseAdj P.code.rel)
  have ready : TreewidthLE (fun x y => graph P x y = true) w :=
    Completion.restrictWidth (fun x y => (graph_iff P x y).mp) (treewidth_attained _)
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp ((exactly w).mpr ready)
  have miss (i : ℕ) (lt : i < w) : test i = none := by
    cases e : test i with
    | none => rfl
    | some u =>
      have ok := (exactly i).mp (by rw [e]; rfl)
      have yes : TreewidthLE (HasseAdj P.code.rel) i :=
        Completion.restrictWidth (fun x y => (graph_iff P x y).mpr) ok
      exact (lt.not_ge (Nat.sInf_le (s := {j | TreewidthLE (HasseAdj P.code.rel) j}) yes)).elim
  have eq : firstTree test P.code.N 0 = (w,t) :=
    firstTree_eq miss hit (Nat.zero_le _) (by rw [zero_add]; exact Atoms.width_size P)
  obtain ⟨l,a,c,s⟩ := read _ _ hit
  rw [fromTrials,eq]
  exact treeRows_both l a c s rfl

def compactReport (P : Poset) (t p : ℕ) : Solution :=
  let d := Improve.chooseGuide (graph P) t p
  let h := Improve.chooseGuide_spec (graph_sym P) t p
  fromTrials P fun k => Interior.Weave.search (graph P) k d (graph_sym P) h.1 h.2.1 h.2.2

theorem compactReport_both (P : Poset) (t p : ℕ) : Both P (compactReport P t p) := by
  let h := Improve.chooseGuide_spec (graph_sym P) t p
  exact fromTrials_both _ (fun k => Interior.Weave.search_iff k (graph_sym P) h.1 h.2.1 h.2.2)
    fun k => (Interior.Weave.search_spec k (graph_sym P) h.1 h.2.1 h.2.2).2

def roseReport (P : Poset) (r : Many.Rose P.code.N) (link : r.Linked) (cov : r.Covers (graph P)) :
    Solution :=
  fromTrials P fun k => Many.Converse.decideWidth k (graph_sym P) link cov

theorem roseReport_both (link : r.Linked) (cov : r.Covers (graph P)) (all : r.names = univ) :
    Both P (roseReport P r link cov) := by
  refine fromTrials_both _ (fun k => Many.Converse.exact_width k (graph_sym P) link cov all) ?_
  intro k t hit
  have h := (Many.search_sound (graph_sym P)
    (Many.Converse.network (graph P) k r ∅ link cov (empty_subset _)) hit).1
  exact ⟨h.linked,h.names.trans all,h.cover,h.small⟩

end HasseJump.Frontier.Exact.Corridor
