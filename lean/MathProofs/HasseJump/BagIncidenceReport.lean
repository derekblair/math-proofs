import MathProofs.HasseJump.BagIncidenceCode
import MathProofs.HasseJump.BagCompletionReport

/-! # A single report using only height-two width decisions

Use the fixed cutoff one on the original order. Otherwise all external
queries have the same size. Their budgets run from two to the exact
width, and the largest actual width of any query is at most one more.
-/

namespace HasseJump.Frontier.Exact.Incidence
open HasseTreedepth Param Completion Transfer.Traversal
noncomputable section

abbrev Oracle := ℕ → Poset → Bool

def service (d : Oracle) (n : ℕ) : Service n :=
  fun k G => if 2 ≤ k then d k (query G) else false

def solve (P : Poset) (d : Oracle) : Solution :=
  if Atoms.least P 1 ≤ 1 then Atoms.joint P 1 else output P (service d P.code.N)

def Answers (d : Oracle) (n w : ℕ) :=
  ∀ k, 2 ≤ k → k ≤ w → ∀ Q : Poset, Q.code.N = n+n*n → Q.code.height ≤ 2 →
    TreewidthLE (HasseAdj Q.code.rel) (w+1) →
    (d k Q = true ↔ TreewidthLE (HasseAdj Q.code.rel) k)

variable {P : Poset} {d : Oracle} {n w : ℕ}

theorem usable (ok : Answers d n w) (two : 2 ≤ w)
    {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ w) (G : Fin n → Fin n → Prop)
    (fit : TreewidthLE G (w+1)) :
    service d n k G = true ↔ TreewidthLE G k := by
  rw [service,if_pos lo]
  exact (ok k lo hi (query G) (size G) (short G) ((query_iff (k := w+1) G (by omega)).mpr fit)).trans
    (query_iff G lo)

theorem locate (ok : Answers d P.code.N (treewidth (HasseAdj P.code.rel)))
    (two : 2 ≤ treewidth (HasseAdj P.code.rel)) :
    budget P (service d P.code.N) = treewidth (HasseAdj P.code.rel) := by
  let w := treewidth (HasseAdj P.code.rel)
  let ask := service d P.code.N
  have fit : TreewidthLE (Completion.base P) (w+1) := by
    obtain ⟨D⟩ := base_width P
    exact ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,fun i => Nat.le_succ_of_le (D.small i),
      D.home,D.occurs,D.above,D.connected,D.edge⟩⟩
  obtain ⟨lo,yes⟩ := seek_spec (fun k => ask k (Completion.base P)) (P.code.N+1) 0 w
    (Nat.zero_le _) (by rw [Nat.zero_add]; exact Nat.le_succ_of_le (Atoms.width_size P))
    ((usable ok two two le_rfl _ fit).mpr (base_width P))
  let k := budget P ask
  change ask k (Completion.base P) = true at yes
  have large : 2 ≤ k := by
    by_contra small
    simp [ask,service,small] at yes
  have width := (usable ok two large lo _ fit).mp yes
  have sub : Inside (HasseAdj P.code.rel) (Completion.base P) := fun _ _ e => .inr e
  exact le_antisymm lo (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t})
    (restrictWidth sub width))

theorem solve_spec (ok : Answers d P.code.N (treewidth (HasseAdj P.code.rel))) :
    let s := solve P d
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧ s.2.2.2.length = 2*P.code.N+1 ∧
      ∀ a : Solution, solutionBit P a = true → s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1 := by
  by_cases low : Atoms.least P 1 ≤ 1
  · rw [solve,if_pos low]
    obtain ⟨pass,same,_,eq,len⟩ := Atoms.joint_spec P 1 ((Atoms.enabled_iff P 1).mp low)
    exact ⟨pass,same,eq,len,fun a ha => ⟨(solutionBit_bounds P ha).1,
      eq.le.trans (solutionBit_bounds P ha).2.2⟩⟩
  rw [solve,if_neg low]
  have two : 2 ≤ treewidth (HasseAdj P.code.rel) :=
    Nat.lt_of_not_ge (mt (Atoms.enabled_iff P 1).mpr low)
  have eq := locate ok two
  apply output_at eq
  rw [eq]
  exact fun G fit => usable ok two two le_rfl G fit

end
end HasseJump.Frontier.Exact.Incidence
