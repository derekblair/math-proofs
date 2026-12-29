import MathProofs.HasseJump.BagIncidenceReport

/-! # Instantiating the Boolean interface with the existing exact test

This checks the specification of the interface. The test may spend
time with a vertex exponent depending on the width budget.
-/

namespace HasseJump.Frontier.Exact.Incidence
open HasseTreedepth Param Transfer.Traversal

def decision : Oracle := fun k Q => Atoms.probe Q k

theorem answers (n w : ℕ) : Answers decision n w := by
  intro k _ _ Q _ _ _
  change BagTree.shortBit Q k (Atoms.searchAt Q k k) = true ↔ _
  rw [Atoms.searchAt_iff Q k k le_rfl]
  constructor
  · intro bound
    obtain ⟨D⟩ := treewidth_attained (HasseAdj Q.code.rel)
    exact ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,
      fun i => (D.small i).trans (Nat.succ_le_succ bound),
      D.home,D.occurs,D.above,D.connected,D.edge⟩⟩
  · exact fun h => Nat.sInf_le (s := {t | TreewidthLE (HasseAdj Q.code.rel) t}) h

theorem example_report (P : Poset) :
    let s := solve P decision
    verdict P s = (true,true) ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨pass,_,width,len,_⟩ := solve_spec (P := P) (answers _ _)
  exact ⟨pass,width,len⟩

end HasseJump.Frontier.Exact.Incidence
