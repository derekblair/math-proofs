import MathProofs.HasseJump.BagActiveRows
import MathProofs.HasseJump.StrictPath

/-! # Numbering connected components of the undirected Hasse diagram

The strict path scan is run with loops so an isolated vertex receives
its own number. The number of a component is its greatest vertex.
-/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param Finset Relation

variable (P : Poset)

def step (i j : ℕ) :=
  let g := coverRows P.code
  decide (i = j) || (entry g i j || entry g j i)

def reached (i : ℕ) :=
  (List.range P.code.N).filter (StrictPath.cell (step P) P.code.N i)

def label (i : ℕ) := maxList (reached P i)

def group (i : ℕ) : Finset (Fin P.code.N) := univ.filter fun x => label P x.val = i
def suffix (i : ℕ) : Finset (Fin P.code.N) := univ.filter fun x => i ≤ label P x.val

theorem mem_group (i : ℕ) (x : Fin P.code.N) :
    x ∈ group P i ↔ label P x.val = i := by simp [group]

theorem mem_suffix (i : ℕ) (x : Fin P.code.N) :
    x ∈ suffix P i ↔ i ≤ label P x.val := by simp [suffix]

theorem reached_iff (x y : Fin P.code.N) :
    y.val ∈ reached P x.val ↔
      TransGen (fun a b => a = b ∨ HasseAdj P.code.rel a b) x y := by
  have same : (fun a b : Fin P.code.N => step P a.val b.val = true) =
      (fun a b => a = b ∨ HasseAdj P.code.rel a b) := by
    funext a b
    apply propext
    simp only [step,Bool.or_eq_true,decide_eq_true_eq,Fin.val_inj,entry_coverRows,
      coversB_eq_true,HasseAdj]
  rw [reached,List.mem_filter,List.mem_range,and_iff_right y.isLt]
  change (StrictPath.matrix (step P) P.code.N).rel x y ↔ _
  rw [StrictPath.matrix_rel,same]

theorem label_mem (x : Fin P.code.N) : label P x.val ∈ reached P x.val := by
  have m := (reached_iff P x x).mpr (.single (.inl rfl))
  apply maxList_mem
  intro e
  rw [e] at m
  exact List.not_mem_nil m

theorem label_lt (x : Fin P.code.N) : label P x.val < P.code.N :=
  List.mem_range.mp (List.mem_filter.mp (label_mem P x)).1

theorem label_edge {x y : Fin P.code.N} (e : HasseAdj P.code.rel x y) :
    label P x.val = label P y.val := by
  have le (a b : Fin P.code.N) (h : HasseAdj P.code.rel a b) :
      label P a.val ≤ label P b.val := by
    let z : Fin P.code.N := ⟨_,label_lt P a⟩
    have walk := (reached_iff P a z).mp (label_mem P a)
    exact le_maxList_of_mem ((reached_iff P b z).mpr
      (TransGen.trans (.single (.inr (Or.symm h))) walk))
  exact le_antisymm (le x y e) (le y x (Or.symm e))

/-- A nonempty closed subset of a component must be the whole component.
Membership is constant along walks to the common greatest vertex. -/
theorem closed_eq {i : ℕ} {R : Finset (Fin P.code.N)} (sub : R ⊆ group P i)
    (closed : ∀ x ∈ R, ∀ y, HasseAdj P.code.rel x y → y ∈ R) (ne : R.Nonempty) :
    group P i = R := by
  have along (a b : Fin P.code.N)
      (h : TransGen (fun u v => u = v ∨ HasseAdj P.code.rel u v) a b) :
      a ∈ R ↔ b ∈ R := by
    have one (u v : Fin P.code.N) (e : u = v ∨ HasseAdj P.code.rel u v) :
        u ∈ R ↔ v ∈ R := by
      rcases e with rfl | e
      · exact Iff.rfl
      exact ⟨fun m => closed u m v e,fun m => closed v m u (Or.symm e)⟩
    induction h with
    | single e => exact one _ _ e
    | tail _ e ih => exact ih.trans (one _ _ e)
  obtain ⟨x,hx⟩ := ne
  have eq := (mem_group P i x).mp (sub hx)
  let z : Fin P.code.N := ⟨i,eq ▸ label_lt P x⟩
  have same (a : Fin P.code.N) (ha : a ∈ group P i) : a ∈ R ↔ z ∈ R := by
    apply along a z
    apply (reached_iff P a z).mp
    change i ∈ reached P a.val
    rw [← (mem_group P i a).mp ha]
    exact label_mem P a
  exact Subset.antisymm (fun a ha => (same a ha).mpr ((same x (sub hx)).mp hx)) sub

end HasseJump.Frontier.Exact.Blocks
