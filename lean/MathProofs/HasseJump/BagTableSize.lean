import MathProofs.HasseJump.BagTable

/-! # Size of every intermediate table

The bounds use the selected tape's checks. They do not depend on
the number of candidates, the allowance, or a valid forest order.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Finset BagTree Transfer

def tapeSpace (n : ℕ) := listBudget (2*n+1) (n*n+n+4)
def bankSpace (n : ℕ) := listBudget (3^n) (tapeSpace n)

theorem cell_size {P : Poset} {k : ℕ} {a : Pattern ℕ} {w : Tape}
    (h : cellBit P k a w = true) : csize w ≤ tapeSpace P.code.N := by
  rw [cellBit,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  have len := of_decide_eq_true h.1.1.2
  have ok := h.2
  rw [regionBit,Bool.and_eq_true,shape_range_iff] at ok
  obtain ⟨⟨T,rfl⟩,checks⟩ := ok
  have nd := (cleanRows_iff T).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).1
  unfold tapeSpace
  apply listBudget_bound len
  rintro ⟨tag,b⟩ m
  obtain ⟨p,eq⟩ := record_at Fin.val m
  change b = (T.look p).map Fin.val at eq
  subst b
  have bd : ∀ i ∈ (T.look p).map Fin.val, i < P.code.N := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt
  have size := csize_le_of_entries bd
  rw [List.length_map] at size
  have le : (T.look p).length ≤ P.code.N := by
    rw [← List.toFinset_card_of_nodup (nd p)]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have := Nat.mul_le_mul_right P.code.N le
  have := csize_bool_le tag
  rw [csize_prod]
  omega

theorem bank_size (P : Poset) (k j : ℕ) : csize (bank P k j) ≤ bankSpace P.code.N := by
  cases j with
  | zero =>
    change csize ([] : Bank) ≤ _
    simp [bankSpace,listBudget]
  | succ j =>
    unfold bankSpace
    apply listBudget_bound (bank_length P k j).le
    intro w m
    rw [bank,Function.iterate_succ_apply',nextBank] at m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    change csize (pick (cellBit P k a) (pool a.2 (bank P k j))) ≤ _
    unfold pick
    cases e : (pool a.2 (bank P k j)).find? (cellBit P k a) with
    | none =>
      change csize ([] : Tape) ≤ _
      simp [tapeSpace,listBudget]
    | some v => exact cell_size (List.find?_some e)

theorem bankSpace_poly {A : Type} {s n : A → ℕ} (u : PolyIn n s)
    (v : PolyIn (fun x => 3^(n x)) s) : PolyIn (fun x => bankSpace (n x)) s := by
  have rows := ((PolyIn.const 2).mul u).add (PolyIn.const 1)
  have cells := ((u.mul u).add u).add (PolyIn.const 4)
  have tape := ((rows.mul cells).add rows).add (PolyIn.const 1)
  exact ((v.mul tape).add v).add (PolyIn.const 1)

end HasseJump.Frontier.Exact
