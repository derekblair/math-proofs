import MathProofs.HasseJump.BagCompletionTrial
import MathProofs.HasseJump.BagCompletionTape

/-! # From width decisions to a single minimum-width report

The scan asks about arbitrary graphs on the same vertices. Only
budgets through the true width are relevant. There is no promise
that an attempted insertion will be legal at that width.
-/

namespace HasseJump.Frontier.Exact.Completion
open HasseTreedepth Param Finset BagTree Transfer.Traversal
open scoped Classical
noncomputable section

variable (P : Poset)

def base (x y : Fin P.code.N) := x = y ∨ HasseAdj P.code.rel x y

def missing : List (Fin P.code.N × Fin P.code.N) :=
  (List.finRange P.code.N ×ˢ List.finRange P.code.N).filter fun p =>
    decide (p.1 < p.2 ∧ ¬ HasseAdj P.code.rel p.1 p.2)

theorem covers (x y : Fin P.code.N) :
    base P x y ∨ (x,y) ∈ missing P ∨ (y,x) ∈ missing P := by
  by_cases adj : HasseAdj P.code.rel x y
  · exact .inl (.inr adj)
  rcases lt_trichotomy x y with lt | eq | gt
  · exact .inr (.inl (List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_finRange _⟩,decide_eq_true ⟨lt,adj⟩⟩))
  · exact .inl (.inl eq)
  · exact .inr (.inr (List.mem_filter.mpr ⟨List.mem_product.mpr
      ⟨List.mem_finRange _,List.mem_finRange _⟩,decide_eq_true ⟨gt,fun e => adj (Or.symm e)⟩⟩))

theorem attempts : (missing P).length ≤ P.code.N * P.code.N := by
  unfold missing
  apply (List.length_filter_le _ _).trans
  rw [List.length_product,List.length_finRange]

theorem base_width : TreewidthLE (base P) (treewidth (HasseAdj P.code.rel)) := by
  obtain ⟨D⟩ := treewidth_attained (HasseAdj P.code.rel)
  refine ⟨⟨D.Node,D.finite,D.height,D.forest,D.bag,D.small,D.home,D.occurs,
    D.above,D.connected,?_⟩⟩
  rintro x y (rfl | e)
  · exact ⟨_,D.occurs x,D.occurs x⟩
  · exact D.edge x y e

abbrev Service (n : ℕ) := ℕ → (Fin n → Fin n → Prop) → Bool

variable (ask : Service P.code.N)

def budget := seek (fun k => ask k (base P)) (P.code.N+1) 0

def output : Solution :=
  let k := budget P ask
  let H := fill (ask k) (base P) (missing P)
  (jumpResult P,guess P.code,k,write Fin.val (tree P H (P.code.N+1) univ ∅))

variable {P ask}

theorem budget_eq (ok : ∀ k ≤ treewidth (HasseAdj P.code.rel), Decides (ask k) k) :
    budget P ask = treewidth (HasseAdj P.code.rel) := by
  obtain ⟨lo,yes⟩ := seek_spec (fun k => ask k (base P)) (P.code.N+1) 0 (treewidth (HasseAdj P.code.rel))
    (Nat.zero_le _) (by rw [Nat.zero_add]; exact Nat.le_succ_of_le (Atoms.width_size P))
    ((ok _ le_rfl _).mpr (base_width P))
  have sub : Inside (HasseAdj P.code.rel) (base P) := fun _ _ e => .inr e
  exact le_antisymm lo (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t})
    (restrictWidth sub ((ok _ lo _).mp yes)))

theorem output_at (eq : budget P ask = treewidth (HasseAdj P.code.rel))
    (final : Reliable (ask (budget P ask)) (budget P ask)) :
    let s := output P ask
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧ s.2.2.2.length = 2*P.code.N+1 ∧
      ∀ a : Solution, solutionBit P a = true → s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1 := by
  let k := budget P ask
  let H := fill (ask k) (base P) (missing P)
  let T := tree P H (P.code.N+1) univ ∅
  change k = treewidth (HasseAdj P.code.rel) at eq
  have good : TreewidthLE (base P) k := by rw [eq]; exact base_width P
  obtain ⟨inc,fit,closed⟩ := limited final good (missing P) (covers P)
  have sub : Inside (HasseAdj P.code.rel) H := fun x y e => inc x y (.inr e)
  obtain ⟨valid,len⟩ := extract (P := P) (H := H) sub fit closed
  have le : width (write Fin.val T) ≤ k := (BagTree.width_le Fin.val T k).mpr valid.small
  have real : BagTree.Valid (HasseAdj P.code.rel) T (width (write Fin.val T)) :=
    ⟨valid.full,(BagTree.width_le Fin.val T _).mp le_rfl⟩
  have measured := le_antisymm le (eq.le.trans
    (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.code.rel) t}) real.treewidth))
  have pass : solutionBit P (output P ask) = true := by
    rw [solutionBit,Bool.and_eq_true,reportBit_iff]
    have hi := (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
    exact ⟨jumpResult_checked P,⟨measured,T,rfl,valid⟩,
      ⟨(guess_spec P).1.trans eq.ge,eq.le.trans hi,len.le⟩,rfl⟩
  refine ⟨?_,rfl,eq,len,fun a ha => ⟨(solutionBit_bounds P ha).1,
    eq.le.trans (solutionBit_bounds P ha).2.2⟩⟩
  rw [verdict_eq,pass]
  have same : (output P ask).1.1 = (solution P).1.1 := rfl
  rw [decide_eq_true same] <;> rfl

theorem output_spec (ok : ∀ k ≤ treewidth (HasseAdj P.code.rel), Decides (ask k) k) :
    let s := output P ask
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧ s.2.2.2.length = 2*P.code.N+1 ∧
      ∀ a : Solution, solutionBit P a = true → s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1 := by
  exact output_at (budget_eq ok) (fun H _ => ok _ (budget_eq ok).le H)

end
end HasseJump.Frontier.Exact.Completion
