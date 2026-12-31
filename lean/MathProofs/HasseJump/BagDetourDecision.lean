import MathProofs.HasseJump.BagDetourDirectory
import MathProofs.HasseJump.BagDetourCost
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

/-! # Searching with the generated boundaries

Every positive answer certifies an upper bound. The increasing search
only needs coverage at the optimum, since an incomplete directory at
a smaller budget can never cause a false positive.
-/

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset
open Detour (Area Candidate Geometry boundaries boundaries_card boundaries_mem quota)
open Transfer (listBudget listBudget_bound)
open Transfer.Traversal (seek seek_spec Solution)

def graph (P : Poset) (x y : Fin P.code.N) := Pairs.edge P x.val y.val

theorem graph_iff (P : Poset) (x y : Fin P.code.N) :
    graph P x y = true ↔ HasseAdj P.code.rel x y :=
  Pairs.edge_iff P x y

theorem graph_sym (P : Poset) (x y : Fin P.code.N) : graph P x y = graph P y x := by
  apply Bool.eq_iff_iff.mpr
  rw [graph_iff,graph_iff]
  exact ⟨Or.symm,Or.symm⟩

def directory (P : Poset) (k h : ℕ) : Directory :=
  ((boundaries (graph P) k h).image (Slices.names P)).sort (· ≤ ·)

def rowLimit (n k h : ℕ) :=
  (1 + n * (quota n k h + quota n k h * quota n k h)) * 2^(k+1) + 1

theorem directory_length (P : Poset) (k h : ℕ) :
    (directory P k h).length ≤ rowLimit P.code.N k h := by
  rw [directory,Finset.length_sort]
  exact card_image_le.trans (boundaries_card (graph P) k h)

theorem directory_size (P : Poset) (k h : ℕ) :
    csize (directory P k h) ≤
      listBudget (rowLimit P.code.N k h) (listBudget P.code.N P.code.N) := by
  apply listBudget_bound (directory_length P k h)
  intro w m
  rw [directory,Finset.mem_sort] at m
  obtain ⟨B,_,rfl⟩ := mem_image.mp m
  rw [Slices.names]
  apply listBudget_bound
  · rw [List.length_map,row_length]
    exact (card_le_univ B).trans_eq (Fintype.card_fin _)
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact y.isLt

variable {P : Poset} {k h : ℕ}

/-- Only containment is required. This allows a decomposition with
smaller auxiliary bags inside its maximal bags. -/
def Supported (T : Decomposition (HasseAdj P.code.rel) k) : Prop :=
  ∀ i, ∃ B : Area P.code.N,
    Candidate (graph P) univ B ∧ B.card ≤ k+1 ∧ T.bag i ⊆ B

variable {T : Decomposition (HasseAdj P.code.rel) k}

theorem supported_of_candidate (rows : ∀ i, Candidate (graph P) univ (T.bag i)) :
    Supported T :=
  fun i => ⟨T.bag i,rows i,T.small i,Subset.rfl⟩

theorem directory_covers (ready : Geometry (graph P) k h ∨ P.code.N ≤ 2*h-1)
    (rows : Supported T) : Covers T (directory P k h) := by
  have add (X : Area P.code.N) (m : X ∈ boundaries (graph P) k h) :
      Slices.names P X ∈ directory P k h := by
    rw [directory,Finset.mem_sort]
    exact mem_image.mpr ⟨X,m,rfl⟩
  refine ⟨add ∅ (mem_insert_self _ _),?_⟩
  intro i X sub
  obtain ⟨B,c,sz,inc⟩ := rows i
  exact add X (boundaries_mem (graph_sym P) ready c sz (sub.trans inc))

def trial (P : Poset) (k h : ℕ) := accepts P (directory P k h) k

theorem trial_sound (yes : trial P k h = true) : treewidth (HasseAdj P.code.rel) ≤ k :=
  sound (W := directory P k h) yes

theorem trial_complete (ready : Geometry (graph P) k h ∨ P.code.N ≤ 2*h-1)
    (rows : Supported T) : trial P k h = true :=
  complete (directory_covers ready rows)

theorem trial_iff (ready : Geometry (graph P) k h ∨ P.code.N ≤ 2*h-1)
    (model : treewidth (HasseAdj P.code.rel) ≤ k →
      ∃ D : Decomposition (HasseAdj P.code.rel) k, Supported D) :
    trial P k h = true ↔ treewidth (HasseAdj P.code.rel) ≤ k := by
  refine ⟨trial_sound,fun le => ?_⟩
  obtain ⟨D,rows⟩ := model le
  exact trial_complete ready rows

/-- The directory producer still needs a cost bound. -/
theorem pts_trial {M : CostModel} {A : Type} [Code A] {Q : A → Poset} {K H : A → ℕ}
    (p : PTS M Q) (k : PTS M K)
    (w : PTS M fun x => directory (Q x) (K x) (H x)) :
    PTS M fun x => trial (Q x) (K x) (H x) :=
  pts_accepts p w k

def firstWidth (P : Poset) (h : ℕ) := seek (fun i => trial P i h) P.code.N 0

theorem firstWidth_eq (ready : Geometry (graph P) k h ∨ P.code.N ≤ 2*h-1)
    (rows : Supported T) (best : k = treewidth (HasseAdj P.code.rel)) :
    firstWidth P h = k := by
  have hi : k ≤ 0 + P.code.N := by rw [best,zero_add]; exact Atoms.width_size P
  obtain ⟨le,ok⟩ := seek_spec (fun i => trial P i h) P.code.N 0 k (Nat.zero_le _) hi
    (trial_complete ready rows)
  exact le_antisymm le (best.le.trans (trial_sound ok))

def joint (P : Poset) (h : ℕ) : Solution :=
  report P (directory P (firstWidth P h) h) (firstWidth P h)

theorem joint_checked (ready : Geometry (graph P) k h ∨ P.code.N ≤ 2*h-1)
    (rows : Supported T) (best : k = treewidth (HasseAdj P.code.rel))
    {d : Incidence.Coded.Question → Bool} (ok : Incidence.Coded.Correct d) :
    Incidence.Coded.Review.check d (P,joint P h) = ((true,true),true) ∧
      (joint P h).2.2.2.length = 2*P.code.N+1 := by
  unfold joint
  rw [firstWidth_eq ready rows best]
  exact checked (directory_covers ready rows) best ok

/-- Taking a wide path allowance removes the geometry hypothesis. -/
theorem wide_checked (rows : Supported T) (best : k = treewidth (HasseAdj P.code.rel)) :
    Incidence.Coded.Review.check Incidence.Coded.Review.exhaustive
      (P,joint P (P.code.N+1)) = ((true,true),true) ∧
      (joint P (P.code.N+1)).2.2.2.length = 2*P.code.N+1 :=
  joint_checked (h := P.code.N+1) (.inr (by omega)) rows best Incidence.Coded.Review.exhaustive_ok

end HasseJump.Frontier.Exact.Corridor
