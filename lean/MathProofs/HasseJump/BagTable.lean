import MathProofs.HasseJump.BagCell

/-! # A synchronous table of ternary keys

Every entry is replaced, including entries for smaller interiors.
The empty tape denotes failure. It cannot encode even an empty leaf.
-/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param BagTree

abbrev Bank := List Tape

def pool (b : List ℕ) (d : Bank) : Bank :=
  let live := d.filter fun w => decide (0 < w.length)
  [(true,b)] :: live.flatMap fun l => live.map fun r => l ++ r ++ [(false,b)]

def pick (p : Tape → Bool) (l : Bank) : Tape := (l.find? p).getD []

theorem pick_pass {p : Tape → Bool} {l : Bank} {w : Tape}
    (m : w ∈ l) (ok : p w = true) : p (pick p l) = true := by
  unfold pick
  cases e : l.find? p with
  | none => exact (List.find?_eq_none.mp e w m ok).elim
  | some v => exact List.find?_some e

def nextBank (P : Poset) (k : ℕ) (keys : List (Pattern ℕ)) (d : Bank) : Bank :=
  keys.map fun a => pick (cellBit P k a) (pool a.2 d)

def bank (P : Poset) (k j : ℕ) : Bank :=
  (nextBank P k (assignments (List.range P.code.N)))^[j] []

theorem bank_length (P : Poset) (k j : ℕ) :
    (bank P k (j+1)).length = 3^P.code.N := by
  rw [bank,Function.iterate_succ_apply',nextBank,List.length_map,assignments_length,
    List.length_range]

theorem pool_tip (d : Bank) (b : List ℕ) : [(true,b)] ∈ pool b d :=
  List.mem_cons_self

theorem pool_fork {d : Bank} {l r : Tape} (b : List ℕ)
    (hl : l ∈ d) (hr : r ∈ d) (pl : 0 < l.length) (pr : 0 < r.length) :
    l ++ r ++ [(false,b)] ∈ pool b d :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true pl⟩,
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true pr⟩,rfl⟩⟩)

variable {P : Poset} {k j : ℕ} {S B : Finset (Fin P.code.N)}

/-- Rechecking the selected tape gives the same interface even if
another candidate passed first. -/
theorem retain (d : Disjoint S B) {T : BagTree (Fin P.code.N)}
    (h : Witness P k S B T)
    (m : write Fin.val T ∈ pool (key S B).2 (bank P k j)) :
    ∃ U, write Fin.val U ∈ bank P k (j+1) ∧ Witness P k S B U := by
  have ok := (cellBit_iff P k S B _).mpr ⟨T,rfl,h⟩
  obtain ⟨U,eq,valid⟩ := (cellBit_iff P k S B _).mp (pick_pass m ok)
  refine ⟨U,?_,valid⟩
  rw [bank,Function.iterate_succ_apply',nextBank]
  exact List.mem_map.mpr ⟨key S B,key_mem d,eq⟩

end HasseJump.Frontier.Exact
