import MathProofs.HasseJump.BagLeafThreshold
import MathProofs.HasseJump.BagLeafOutput

/-! # Both optima by an adaptive search on a single guide

At every budget a successful local tree suffices. A local failure
needs either a checked obstruction or an exact unrestricted test.
Only the first successful tree is used to produce the tape.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Guide Detour.Leaf Detour.Leaf.Improve
open Transfer.Traversal (Solution)

variable {P : Poset} {d : GuideTree P.code.N}
  {maps : ℕ → Detour.Area P.code.N → Fin P.code.N → Fin P.code.N}

def firstGuide (P : Poset) (d : GuideTree P.code.N)
    (maps : ℕ → Detour.Area P.code.N → Fin P.code.N → Fin P.code.N) :=
  firstTree (fun k => Improve.adaptive (graph P) k d (maps k)) P.code.N 0

theorem firstGuide_spec (link : d.Linked) (all : d.names = univ) (edges : d.Covers (graph P)) :
    let ans := firstGuide P d maps
    ans.1 = treewidth (HasseAdj P.code.rel) ∧ ans.2.Linked ∧ ans.2.names = univ ∧
    ans.2.Covers (graph P) ∧ Small ans.1 ans.2 ∧ forks ans.2 ≤ P.code.N + 2 * forks d := by
  let w := treewidth (HasseAdj P.code.rel)
  let test := fun k => Improve.adaptive (graph P) k d (maps k)
  have ready : TreewidthLE (fun x y => graph P x y = true) w :=
    Completion.restrictWidth (fun x y => (graph_iff P x y).mp) (treewidth_attained _)
  obtain ⟨t,hit⟩ := (Improve.adaptive_iff (maps := maps w) (graph_sym P) link all edges).mpr ready
  have miss (i : ℕ) (lt : i < w) : test i = none := by
    cases e : test i with
    | none => rfl
    | some u =>
      have ok := (Improve.adaptive_iff (maps := maps i) (k := i) (graph_sym P) link all edges).mp ⟨u,e⟩
      have yes : TreewidthLE (HasseAdj P.code.rel) i :=
        Completion.restrictWidth (fun x y => (graph_iff P x y).mpr) ok
      exact (lt.not_ge (Nat.sInf_le (s := {j | TreewidthLE (HasseAdj P.code.rel) j}) yes)).elim
  have eq : firstGuide P d maps = (w,t) :=
    firstTree_eq miss hit (Nat.zero_le _) (by rw [zero_add]; exact Atoms.width_size P)
  simp only [eq]
  exact ⟨rfl,Improve.adaptive_some (graph_sym P) link all edges hit⟩

def viaGuide (P : Poset) (d : GuideTree P.code.N)
    (maps : ℕ → Detour.Area P.code.N → Fin P.code.N → Fin P.code.N) : Solution :=
  let ans := firstGuide P d maps
  report P (treeRows P ans.2) ans.1

theorem viaGuide_both (link : d.Linked) (all : d.names = univ) (edges : d.Covers (graph P)) :
    Both P (viaGuide P d maps) := by
  obtain ⟨best,l,a,c,s,_⟩ := firstGuide_spec (maps := maps) link all edges
  exact treeRows_both l a c s best

def automaticGuide (P : Poset) (t p : ℕ) : Solution :=
  let G := graph P
  let h := chooseGuide G t p
  viaGuide P h (fun k => propose (Improve.improve G k) (fillAdhesions G h))

theorem automaticGuide_both (P : Poset) (t p : ℕ) : Both P (automaticGuide P t p) := by
  obtain ⟨l,a,c⟩ := chooseGuide_spec (graph_sym P) t p
  exact viaGuide_both l a c

end HasseJump.Frontier.Exact.Corridor
