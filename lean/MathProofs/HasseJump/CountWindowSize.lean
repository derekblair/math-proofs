import MathProofs.HasseJump.CountHistogram

/-! # Size of a shared program with several score readouts -/

namespace HasseJump.CountProgram.Window
open Sheets HasseTreedepth Param Builder Guarded
open Frontier.Transfer (listBudget listBudget_bound)
open Binary (pairs)
open scoped Classical
noncomputable section

variable (H : Finset ℤ)

theorem row_limit {V : Type} {k : ℕ} (s : Frontier.Schedule V) (E : Arcs V)
    (small : s.root.length ≤ k) :
    (rows H s E).length ≤ capacity k * H.card := by
  simp only [rows,Finset.length_toList,Sheets.keys,Finset.card_product]
  apply Nat.mul_le_mul_right
  refine ((List.toFinset_card_le _).trans (length_allStates_le _)).trans ?_
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by decide) small)
  exact (Nat.pow_le_pow_left (Nat.le_succ_of_le small) _).trans
    (Nat.pow_le_pow_right (by omega) small)

def budget (n k h m : ℕ) :=
  let a := capacity k * h
  let s := lines n a
  let g := listBudget (n*n) 5
  let p := listBudget s (listBudget (operands a) (g+2*s+6))
  (n+1) + (g + (p + listBudget m (listBudget a (s+5)) + 1) + 1) + 1

variable (P : Poset) (v : Weight (Fin P.code.N))

theorem plan_bound (span : Spans v H) :
    let a := capacity (bagBound P) * H.card
    let p := strip [] (block H P v).1
    Bounded p (operands a) ∧ p.length ≤ lines P.code.N a ∧
      (rows H (selected P) (coversB P.code.rel)).length ≤ a := by
  obtain ⟨hg,n,hn,h⟩ := selected_size P
  let k := bagBound P
  let a := capacity k * H.card
  let C := coversB P.code.rel
  let keys := pairs P.code.N
  have pos : 0 < H.card := Finset.card_pos.mpr ⟨_,span noArcs (by simp [OutOk,noArcs])⟩
  have enough : capacity k ≤ a := Nat.le_mul_of_pos_right _ pos
  have bk : 5*(Frontier.Transfer.Traversal.guess P.code+1)+1 ≤ k := by
    unfold k bagBound
    omega
  have empty : Bounded (strip [] []) (operands a) := by simp [Bounded,strip]
  have bound := assembleFor_bounds (fixes (keys.zip []).reverse) v (rows H) enough
    (fun s E => row_limit H s E) (selected P) C (strip [] []) h bk empty
  rw [← read_buildRows keys v (rows H) [] (selected P) C []] at bound
  have len : (strip [] (block H P v).1).length ≤ 0 + lines n a := bound.2
  rw [Nat.zero_add] at len
  exact ⟨bound.1,len.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))),
    row_limit H _ _ ((root_size h).trans bk)⟩

theorem packet_size (span : Spans v H) (zs : List ℤ) :
    csize (packet H P v zs) ≤ budget P.code.N (bagBound P) H.card zs.length := by
  let keys := pairs P.code.N
  let C := coversB P.code.rel
  let b := block H P v
  let a := capacity (bagBound P) * H.card
  let s := lines P.code.N a
  have size : keys.length = P.code.N * P.code.N := by
    simp only [keys,pairs,List.length_product,List.length_finRange]
  have root : csize (rootMask keys C) ≤ listBudget (P.code.N * P.code.N) 5 := by
    apply mask_size
    simp [rootMask,mask,size]
  have narrow : Narrow (P.code.N * P.code.N) b.1 := by
    rw [← size]
    exact narrow_buildRows keys v (rows H) (selected P) C [] (by simp [Narrow])
  obtain ⟨ok,len,small⟩ := plan_bound H P v span
  have prog := program_size narrow ok len
  have out : csize (zs.map (flags H P v)) ≤ listBudget zs.length (listBudget a (s+5)) := by
    apply listBudget_bound (by rw [List.length_map])
    intro f hf
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
    have sz := flag_size len (rows H (selected P) C) small b.2 (fun r => decide (r.2 = z))
    simp only [addr,strip,List.length_map] at sz
    exact sz
  simp only [packet,budget,csize_prod,csize_nat]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add root (Nat.add_le_add_right (Nat.add_le_add prog out) 1)) 1) _) 1

end
end HasseJump.CountProgram.Window
