import MathProofs.HasseJump.BagRegion

/-! # The interface for replacing a subtree in the width search

A key specifies the interior and the root bag separately. A successful
entry covers their union and has exactly one fork per interior vertex.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Finset BagTree

def cellBit (P : Poset) (k : ℕ) (a : Pattern ℕ) (w : Tape) : Bool :=
  ((decide (w.length = 2*a.1.length+1) && decide (w.length ≤ 2*P.code.N+1)) &&
    (decide (width w ≤ k) && eqN (w.reverse.getD 0 (true,[])).2 a.2)) &&
      regionBit P (a.1 ++ a.2) w

variable {n : ℕ}

def row (B : Finset (Fin n)) := listing (List.finRange n) B

theorem row_nd (B : Finset (Fin n)) : (row B).Nodup :=
  (List.nodup_finRange n).filter _

theorem row_set (B : Finset (Fin n)) : (row B).toFinset = B := by
  ext x
  exact List.mem_toFinset.trans (listed (List.finRange n) (by simp) B x)

theorem row_length (B : Finset (Fin n)) : (row B).length = B.card := by
  rw [← List.toFinset_card_of_nodup (row_nd B),row_set]

def key (S B : Finset (Fin n)) : Pattern ℕ :=
  ((row S).map Fin.val,(row B).map Fin.val)

theorem key_mem {S B : Finset (Fin n)} (d : Disjoint S B) :
    key S B ∈ assignments (List.range n) := by
  let f : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have eq : (List.finRange n).map f = List.range n := by
    apply List.ext_getElem <;> simp [f]
  rw [← eq,Transport.assign]
  exact List.mem_map.mpr ⟨_,assignments_mem (List.finRange n) S B d,rfl⟩

private theorem last_row (T : BagTree (Fin n)) :
    ((write Fin.val T).reverse.getD 0 (true,[])).2 = (T.look []).map Fin.val := by
  cases T <;> simp [write,look]

variable (P : Poset) (k : ℕ) (S B : Finset (Fin P.code.N))

structure Witness (T : BagTree (Fin P.code.N)) : Prop where
  full : CoversRegion (HasseAdj P.code.rel) T (S ∪ B)
  root : T.look [] = row B
  small : ∀ p, (T.look p).length ≤ k+1
  length : (write Fin.val T).length = 2*S.card+1

theorem cellBit_iff (w : Tape) :
    cellBit P k (key S B) w = true ↔
      ∃ T, w = write Fin.val T ∧ Witness P k S B T := by
  have cap : S.card ≤ P.code.N := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have sets : (row S ++ row B).toFinset = S ∪ B := by
    ext x
    simp only [List.mem_toFinset,List.mem_append,mem_union]
    simp only [row,listed (List.finRange P.code.N) (by simp)]
  simp only [cellBit,key,List.length_map,row_length,← List.map_append,Bool.and_eq_true,
    decide_eq_true_eq,eqN_iff,regionBit_iff,sets]
  constructor
  · rintro ⟨⟨⟨len,_⟩,le,root⟩,T,rfl,h⟩
    rw [last_row] at root
    exact ⟨T,rfl,h,List.map_injective_iff.mpr Fin.val_injective root,
      (width_le Fin.val T k).mp le,len⟩
  · rintro ⟨T,rfl,h⟩
    have len := h.length
    exact ⟨⟨⟨len,by omega⟩,(width_le Fin.val T k).mpr h.small,
      by rw [last_row,h.root]⟩,T,rfl,h.full⟩

end HasseJump.Frontier.Exact
