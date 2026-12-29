import MathProofs.HasseJump.ExpressionProbeCapacity
import MathProofs.HasseJump.ExpressionProbeTableSearch

/-! # Reading the minimum rank from the final directory -/

namespace HasseJump.Clique.Search.Probe.Table
open HasseTreedepth Param Finset
open Profiles (target)

variable {p : Poset} {f : Check} {W U : Finset (Fin p.code.N)}
  {b : Bank} {B : Finset (Fin p.code.N × Bool)} {s : Tickets} {j : ℕ}

variable {T : Finset (Fin p.code.N)}

private theorem gain (ok : Checks f) (h : Lists b B) (tab : LayerTable p W U B j s)
    {a : Tag × Bank} (hit : a ∈ exits f p b s) :
    ∃ C, Lists (clip p.code.N (a.1 :: a.2)) C ∧ Matching (target false p) W U C ∧
      C.card = B.card + 1 := by
  obtain ⟨m,test⟩ := List.mem_filter.mp hit
  obtain ⟨t,ht,key,C,bank,move⟩ := tab.origin _ m
  change (!f (p,b,a.1)) = true at test
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,← key,ok p h t] at test
  have fresh : t ∉ C := fun mem => move.vacancy t mem rfl
  obtain ⟨valid,size⟩ := move.valid.add (p := t) (layer_sub (mem_product.mp ht).1)
    move.vacancy (fun m => test (m.trans move.span))
  rw [← key]
  exact ⟨_,(bank.push fresh).trim,valid,size.trans (congrArg Nat.succ move.size)⟩

theorem improve_spec (sub : W ⊆ T) (ok : Checks f) (h : Lists b B)
    (valid : Matching (target false p) W (allowed T W) B) :
    ∃ C, Lists (improve f (input p T W) b) C ∧ Matching (target false p) W (allowed T W) C ∧
      (capacity p T W ≤ C.card ∨ C.card = B.card + 1) := by
  let table := search f (input p T W) b
  let hits := exits f p b table
  have stage : ∃ j, LayerTable p W (allowed T W) B j table ∧
      (hits.length = 0 → j = p.code.N) := search_layer sub ok h valid p.code.N
  obtain ⟨j,tab,atEnd⟩ := stage
  let a := hits.getD 0 ((0,false),[])
  change ∃ C, Lists (bif decide (hits.length = 0) then b else clip p.code.N (a.1 :: a.2)) C ∧ _
  by_cases empty : hits.length = 0
  · rw [decide_eq_true empty,Bool.cond_true]
    have done := (exit_free ok h tab).mp empty
    rw [atEnd empty] at done
    obtain ⟨cert,large⟩ := valid.closed sub (stable p W (allowed T W) B) done
    have best := (solve_spec (G := target false p) sub).minimum _ cert.1
    exact ⟨B,h,valid,Or.inl ((Nat.add_le_add_left best _).trans large)⟩
  · rw [decide_eq_false empty,Bool.cond_false]
    obtain ⟨C,bank,next,size⟩ := gain ok h tab (first_mem empty ((0,false),[]))
    exact ⟨C,bank,next,Or.inr size⟩

theorem rounds_lower (p : Poset) {T W : Finset (Fin p.code.N)} (sub : W ⊆ T)
    (ok : Checks f) (i : ℕ) :
    ∃ B, Lists ((improve f (input p T W))^[i] (seed f (input p T W))) B ∧
      Matching (target false p) W (allowed T W) B ∧ min i (capacity p T W) ≤ B.card := by
  induction i with
  | zero =>
    obtain ⟨B,h,v⟩ := seed_spec ok p T W
    exact ⟨B,h,v,(min_le_left _ _).trans (Nat.zero_le _)⟩
  | succ i ih =>
    obtain ⟨B,h,v,lo⟩ := ih
    obtain ⟨C,bank,valid,step⟩ := improve_spec sub ok h v
    rw [Function.iterate_succ_apply']
    exact ⟨C,bank,valid,by omega⟩

theorem finish_length (p : Poset) {T W : Finset (Fin p.code.N)} (sub : W ⊆ T)
    (ok : Checks f) : (finish f (input p T W)).length = capacity p T W := by
  obtain ⟨B,h,v,lo⟩ := rounds_lower p sub ok p.code.N
  rw [min_eq_right (capacity_le p sub)] at lo
  exact h.length.trans (le_antisymm (matching_le sub v) lo)

theorem values (ok : Checks f) : Numeric.Values (value f) := by
  intro p T W sub
  change (finish f (input p T W)).length -
    (p.code.N - (Cuts.Numeric.code T).length + (Cuts.Numeric.code W).length) = _
  have s := card_sdiff_add_card_eq_card sub
  have n := (card_le_univ T).trans_eq (Fintype.card_fin _)
  have size : (allowed T W).card = p.code.N - T.card + W.card := by
    rw [allowed,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  rw [finish_length p sub ok,Cuts.Numeric.code_length,Cuts.Numeric.code_length,
    capacity,size,Nat.add_sub_cancel_left]

end HasseJump.Clique.Search.Probe.Table
