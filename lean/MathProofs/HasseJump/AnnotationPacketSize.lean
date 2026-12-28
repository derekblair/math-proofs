import MathProofs.HasseJump.AnnotationProgramBounds

/-! # Code nodes in a complete program, including the root directory -/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open HasseTreedepth Param
open CountProgram.Guarded (strip program_size)
open Frontier.Transfer (listBudget listBudget_bound)

def instructions (k n s : ℕ) := 2 * capacity k n * (6*s)

def budget (k n s b : ℕ) :=
  let d := s * (2*b*b+2)
  let z := scale k n
  let m := capacity k n
  let l := instructions k n s
  (d+1) + (listBudget l (listBudget m (listBudget d 5 + 2*l+6)) +
    listBudget z (l+n+8) + 1) + 1

variable {V K : Type} [DecidableEq K] [Fintype K] [DecidableEq V] [Fintype V]
  {ks : List K} {t : Term V K}

theorem directory_size (all : ∀ i, i ∈ ks) (valid : t.Valid) {l : ℕ}
    (len : (compile ks t 0 []).1.length ≤ l) :
    csize (directory (table ks t) (compile ks t 0 []).2) ≤
      listBudget (scale (Fintype.card K) (Fintype.card V)) (l+Fintype.card V+8) := by
  let a := table ks t
  let b := compile ks t 0 []
  have cells := ((compile_works ks t).run [] 0 [] (CountProgram.Builder.Keeps.refl [])).2
  apply listBudget_bound
  · rw [directory,List.length_map]
    exact row_bound all valid
  · intro e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    have name : (b.2 u).1 ≤ (strip [] b.1).length+1 := (cells u hu).1.1
    rw [strip,List.length_map] at name
    have short : b.1.length ≤ l := len
    have mem : u ∈ (a.query []).image Prod.fst := Finset.mem_toList.mp hu
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp mem
    have small : u.2 ≤ Fintype.card V := by
      rw [← eq]
      exact (stored_size all valid hx).trans (Finset.card_le_univ _)
    have bit := csize_bool_le (pass u.1)
    change (b.2 u).1+1 + (csize (pass u.1) + (u.2+1) + 1) + 1 ≤ _
    omega

theorem packet_size (all : ∀ i, i ∈ ks) (valid : t.Valid) :
    csize (prepare ks t) ≤ budget (Fintype.card K) (Fintype.card V) t.nodes ks.length := by
  let d := t.nodes * (2*ks.length*ks.length+2)
  let l := instructions (Fintype.card K) (Fintype.card V) t.nodes
  let b := compile ks t 0 []
  have width : (table ks t).width ≤ d := width_bound all t
  have growth := compile_limits all valid 0 [] d
    (by rw [Nat.zero_add]; exact width)
    (by simp [CountProgram.Guarded.Narrow]) (by simp [CountProgram.Builder.Bounded,strip])
  have len : b.1.length ≤ l := by
    have le := growth.len
    rw [List.length_nil,Nat.zero_add] at le
    exact le
  have size : (strip [] b.1).length ≤ l := by rw [strip,List.length_map]; exact len
  have prog := program_size growth.masks growth.lines size
  have root := directory_size all valid len
  simp only [prepare,budget,csize_prod,csize_nat]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.succ_le_succ width)
    (Nat.add_le_add_right (Nat.add_le_add prog root) 1)) 1

end HasseJump.Clique.Verifier.Sparse.Circuit
