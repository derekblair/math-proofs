import MathProofs.HasseJump.WeightedLayout
import MathProofs.HasseJump.SlotSyntaxGrid
import MathProofs.HasseJump.CountTargetInput
import MathProofs.HasseJump.Storage

/-! # Small named inputs with large root directories

Use k+1 colours and m vertices in each colour. The empty sign and
magnitude lists specify the all-zero matrix by the usual defaults.
The tape contains the individual names, even at zero weights.
-/

namespace HasseJump.Clique.Verifier.Weighted.Lines
open HasseTreedepth Param
open Slots.Syntax (Source encode OpCode)
open CountProgram.Targets (Weights signed)
open Frontier.Transfer (listBudget listBudget_bound)

abbrev Input := Source × Weights
abbrev Vertex (k m : ℕ) := Fin (k+1) × Fin m

def vertices (k m : ℕ) : List (Vertex k m) :=
  List.finRange (k+1) ×ˢ List.finRange m

def expression (k m : ℕ) := Blocks.line (0 : Fin (k+1)) (vertices k m)

variable {k m : ℕ}

def name (x : Vertex k m) := x.1.val*m + x.2.val

def request (k m : ℕ) : Input :=
  ((k+1,(k+1)*m,encode name Fin.val (expression k m)),[],[])

theorem all_vertices (x : Vertex k m) : x ∈ vertices k m := by
  exact List.mem_product.mpr ⟨by simp,by simp⟩

theorem presents (k m : ℕ) : (expression k m).Presents true (fun _ _ => False) :=
  Blocks.presents _ ((List.nodup_finRange _).product (List.nodup_finRange _)) all_vertices

theorem zero_weights (k m : ℕ) (e : Fin ((k+1)*m) × Fin ((k+1)*m)) :
    signed ((k+1)*m) (request k m).2 e = 0 := by
  simp [signed,request,entry,Binary.weight,Binary.value]

private theorem next (x : Vertex k m) {i : ℕ} (h : x.1.val < i) : name x < i*m := by
  have upper := Nat.mul_le_mul_right m (show x.1.val+1 ≤ i from h)
  rw [Nat.succ_mul] at upper
  unfold name
  exact lt_of_lt_of_le (Nat.add_lt_add_left x.2.isLt _) upper

theorem name_lt (x : Vertex k m) : name x < (k+1)*m := next x x.1.isLt

theorem name_injective (k m : ℕ) : Function.Injective (@name k m) := by
  intro x y h
  have a : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with lt|eq|gt
    · have ge : y.1.val*m ≤ name x := by rw [h]; exact Nat.le_add_right _ _
      exact False.elim ((next x lt).not_ge ge)
    · exact eq
    · have ge : x.1.val*m ≤ name y := by rw [← h]; exact Nat.le_add_right _ _
      exact False.elim ((next y gt).not_ge ge)
  unfold name at h
  rw [a] at h
  exact Prod.ext (Fin.ext a) (Fin.ext (Nat.add_left_cancel h))

theorem line_length (xs : List (Vertex k m)) :
    (encode name Fin.val (Blocks.line (0 : Fin (k+1)) xs)).length = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Blocks.line,encode,List.length_append,List.length_append,ih,encode,
      List.length_singleton,List.length_singleton,List.length_cons]
    omega

theorem instruction (xs : List (Vertex k m)) (op : OpCode)
    (h : op ∈ encode name Fin.val (Blocks.line (0 : Fin (k+1)) xs)) :
    csize op ≤ (k+1)*m+k+10 := by
  induction xs with
  | nil =>
    rw [Blocks.line,encode,List.mem_singleton] at h
    subst op
    change 5 ≤ (k+1)*m+k+10
    omega
  | cons x xs ih =>
    rw [Blocks.line,encode,encode,List.mem_append,List.mem_append,
      List.mem_singleton,List.mem_singleton] at h
    rcases h with (rfl|mem)|rfl
    · have := name_lt x
      simp only [csize_prod,csize_nat]
      omega
    · exact ih mem
    · simp only [csize_prod,csize_nat]
      omega

theorem request_size (k m : ℕ) :
    csize (request k m) ≤ 6*(k+12)^2 * (m+1)^2 := by
  let n := (k+1)*m
  let D := (k+12)*(m+1)
  have big : n+k+10 ≤ D := by unfold D n; nlinarith
  have positive : 1 ≤ D := by omega
  have tape : csize (encode name Fin.val (expression k m)) ≤ listBudget (2*D) D := by
    apply listBudget_bound
    · rw [expression,line_length,vertices,List.length_product,List.length_finRange,
        List.length_finRange]
      change 2*n+1 ≤ 2*D
      omega
    · exact fun a ha => (instruction (vertices k m) a ha).trans big
  rw [Nat.mul_assoc,← mul_pow]
  change csize (k+1,n,encode name Fin.val (expression k m)) + 3 + 1 ≤ 6*D^2
  rw [csize_prod,csize_prod,csize_nat,csize_nat]
  unfold listBudget at tape
  nlinarith

end HasseJump.Clique.Verifier.Weighted.Lines
