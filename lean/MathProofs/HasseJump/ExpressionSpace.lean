import MathProofs.HasseJump.ExpressionHasse
import MathProofs.HasseJump.Storage

/-! # Sizes of the named tapes in the search and in its answer -/

namespace HasseJump.Clique.Search
open HasseTreedepth Param Slots.Syntax Frontier.Transfer

variable {n k : ℕ}

private theorem instruction {t : Term (Fin n) (Fin k)} {p : OpCode}
    (h : p ∈ encode Fin.val Fin.val t) : csize p ≤ 2*k+n+9 := by
  induction t with
  | empty i =>
    rw [encode,List.mem_singleton] at h
    subst p
    simp only [csize_prod,csize_nat]
    omega
  | leaf x i =>
    rw [encode,List.mem_singleton] at h
    subst p
    simp only [csize_prod,csize_nat]
    omega
  | fork l r il ir =>
    rw [encode,List.mem_append,List.mem_append,List.mem_singleton] at h
    rcases h with (a|b)|rfl
    · exact il a
    · exact ir b
    · simp only [csize_prod,csize_nat]
      omega
  | paint i j t ih =>
    rw [encode,List.mem_append,List.mem_singleton] at h
    rcases h with m|rfl
    · exact ih m
    · simp only [csize_prod,csize_nat]
      omega
  | link i j t ih =>
    rw [encode,List.mem_append,List.mem_singleton] at h
    rcases h with m|rfl
    · exact ih m
    · simp only [csize_prod,csize_nat]
      omega

def tapeBudget (n k : ℕ) := listBudget (horizon n) (2*k+n+9)

theorem named_size {t : Term (Fin n) (Fin k)} (len : (named t).length ≤ horizon n) :
    csize (named t) ≤ tapeBudget n k :=
  listBudget_bound len (fun _ m => instruction m)

theorem bank_size (d : Bool) (G : Fin n → Fin n → Prop) [DecidableRel G] (k j : ℕ) :
    csize ((bank d G (List.finRange n) (List.finRange k) j).map named) ≤
      listBudget (capacity n k) (tapeBudget n k) := by
  apply listBudget_bound
  · simpa only [List.length_map,List.length_finRange] using
      bank_length d G (List.finRange n) (List.finRange k) j
  intro w m
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp m
  apply named_size
  rw [named,encode_length]
  simpa only [List.length_finRange] using (bank_entry ht).1

def space (n k : ℕ) :=
  (n+2+4*(n+1)^2) + ((k+1) + tapeBudget n k + 1) + 1

theorem prepared_size (P : Poset) :
    csize (prepare P) ≤ space P.code.N (coverWidth P) := by
  obtain ⟨t,_,eq,len⟩ := prepare_spec P
  rw [eq,Orientation.input,csize_prod,csize_prod,csize_nat,space]
  exact Nat.add_le_add_right (Nat.add_le_add (PosetCode.csize_le P.code)
    (Nat.add_le_add_right (Nat.add_le_add_left (named_size len) _) _)) _

end HasseJump.Clique.Search
