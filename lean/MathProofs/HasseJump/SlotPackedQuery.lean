import MathProofs.HasseJump.SlotPackedArithmetic

/-! # From a prepared grid to every conditioned binary count -/
namespace HasseJump.Clique.Slots.Packed
open Binary (Word)
open CountWord Finset

/-- Vertex count, two mark counts and the matrix of prepared programs. -/
abbrev Job := ℕ × ℕ × ℕ × Packets.Matrix

def packed (q : Job) :=
  let m := 2*q.1+1
  extractWord ((q.1+1)*m) m q.2.1 q.2.2.1 (Packets.run q.2.2.2)

def fields (n : ℕ) (w : Word) :=
  (List.range (n+1)).map fun j => block (2*n+1) j w

def histogram (q : Job) := fields q.1 (packed q)

theorem field_length (q : Job) (j : ℕ) :
    (block (2*q.1+1) j (packed q)).length = 2*q.1+1 := block_length _ _ _

open scoped Classical
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
  {C : V → V → Bool} {t : Term V K}

def prepare (t : Term V K) (p : Request V) : Job :=
  if Disjoint (marks p false) (marks p true) then
    (Fintype.card V,(marks p false).card,(marks p true).card,Packets.grid t p)
  else (Fintype.card V,0,0,[])

theorem prepare_card (t : Term V K) (p : Request V) :
    (prepare t p).1 = Fintype.card V := by unfold prepare; split <;> rfl

private theorem missing (m a b : ℕ) : evaluateGrid m [] a b = 0 := by
  rw [evaluateGrid]
  have skip {α : Type} (i : ℕ) (z : α) : ([] : List α).getD i z = z := by
    cases i <;> rfl
  rw [skip,skip]
  simp [Packets.polynomial]

theorem packed_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (p : Request V) :
    Binary.value (packed (prepare t p)) =
      ∑ j ∈ range (Fintype.card V+1), count C p j * (2^(2*Fintype.card V+1))^j := by
  have bound := packed_lt (count_small C p) (Fintype.card V+1)
  by_cases dis : Disjoint (marks p false) (marks p true)
  · rw [prepare,ite_eq_left dis]
    exact extractWord_eq (project_eq h d hd p dis _) bound
  · have empty (j : ℕ) : count C p j = 0 := by
      rw [count,← query_eq h d hd j p,query,ite_eq_right dis]
    rw [prepare,ite_eq_right dis]
    refine extractWord_eq (u := 0) (v := 0) (xs := []) ?_ bound
    simp [project,Grid.applyGrid,missing,empty]

theorem field_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (p : Request V)
    {j : ℕ} (hj : j < Fintype.card V+1) :
    Binary.value (block (2*Fintype.card V+1) j (packed (prepare t p))) = count C p j :=
  block_eq (count_small C p) (packed_eq h d hd p) hj

theorem histogram_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (p : Request V) :
    (histogram (prepare t p)).map Binary.value =
      (List.range (Fintype.card V+1)).map fun j =>
        (PrefixRank.fiber bit (atSize C j) p).card := by
  rw [histogram,prepare_card,fields,List.map_map]
  apply List.map_congr_left
  intro j hj
  exact field_eq h d hd p (List.mem_range.mp hj)

end
end HasseJump.Clique.Slots.Packed
