import MathProofs.HasseJump.ThinInputData
import MathProofs.HasseTreedepth.WeftOne

/-! # A thin query for one multiset of block values

Columns name blocks. Each row carries a possible value. A test names
at most one column per value, using zero for absence and j+1 for j.
The first q sets force a hitting word to be a permutation, so a block
cannot use two different values to satisfy two different tests.
-/

namespace HasseJump.Thin.Palette
open HasseTreedepth

abbrev Tests := List (List ℕ)

variable {q : ℕ}

def Accepts (T : Tests) (v : Fin q → ℕ) : Prop :=
  ∀ t ∈ T, ∃ j : Fin q, t.getD (v j) 0 = j.val + 1

def decode (q d : ℕ) : Option (Fin q) :=
  if h : 0 < d ∧ d ≤ q then some ⟨d-1,by omega⟩ else none

theorem decode_eq (d : ℕ) (j : Fin q) : decode q d = some j ↔ d = j.val+1 := by
  unfold decode
  split
  · rw [Option.some.injEq,← Fin.val_inj]
    change d-1 = j.val ↔ d = j.val + 1
    omega
  · exact iff_of_false (by intro h; cases h) (by omega)

def cell (q : ℕ) (T : Tests) (i v : ℕ) :=
  bif decide (i < q) then i+1 else (T.getD (i-q) []).getD v 0

def query (T : Tests) (w : Fin q → ℕ) : Grid where
  q := q
  m := q + T.length
  cells i r := decode q (cell q T i.val (w r))

theorem hits_iff (T : Tests) (w : Fin q → ℕ) :
    Hits (query T w).cells ↔ ∃ p : Equiv.Perm (Fin q), Accepts T (w ∘ p) := by
  change (∃ f : Fin q → Fin q, ∀ i : Fin (q + T.length), ∃ r : Fin q,
    decode q (cell q T i.val (w r)) = some (f r)) ↔ _
  simp only [decode_eq]
  constructor
  · rintro ⟨f,h⟩
    have onto : Function.Surjective f := by
      intro j
      obtain ⟨r,hr⟩ := h ⟨j.val,by omega⟩
      change cell q T j.val (w r) = (f r).val + 1 at hr
      rw [cell,decide_eq_true j.isLt,Bool.cond_true] at hr
      exact ⟨r,Fin.ext (Nat.succ.inj hr.symm)⟩
    let e := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
    refine ⟨e.symm,?_⟩
    intro t ht
    obtain ⟨i,hi,eq⟩ := List.exists_getD_of_mem [] ht
    obtain ⟨r,hr⟩ := h ⟨q+i,by omega⟩
    change cell q T (q+i) (w r) = (e r).val + 1 at hr
    rw [cell,decide_eq_false (by omega : ¬ q+i < q),Bool.cond_false,
      Nat.add_sub_cancel_left,eq] at hr
    exact ⟨e r,by rw [Function.comp_apply,e.symm_apply_apply]; exact hr⟩
  · rintro ⟨p,h⟩
    refine ⟨p.symm,fun i => ?_⟩
    by_cases hi : i.val < q
    · let j : Fin q := ⟨i.val,hi⟩
      exact ⟨p j,by rw [cell,decide_eq_true hi,Bool.cond_true,p.symm_apply_apply]⟩
    · obtain ⟨j,hj⟩ := h _ (List.mem_of_getD T [] (show i.val-q < T.length by omega))
      exact ⟨p j,by rw [cell,decide_eq_false hi,Bool.cond_false,p.symm_apply_apply]; exact hj⟩

end HasseJump.Thin.Palette
