import MathProofs.HasseJump.ThinSAT

/-! # Restriction to well-formed signed clauses with Boolean assignments

The promise is part of the domain. The unary data of the list machine
is exactly the code of the input, without any validity certificate.
-/

namespace HasseJump.Thin.ThreeSAT
open HasseTreedepth Param

def Legal (x : SAT.Formula) : Prop :=
  ∀ t ∈ x.2, t.length ≤ 3 ∧ ∀ l ∈ t, l.1 < x.1 ∧ l.2 < 2

abbrev Input := {x : SAT.Formula // Legal x}

instance : Code Input := Code.via Subtype.val Subtype.val_injective

def Models (x : Input) : Prop :=
  ∃ f : Fin x.val.1 → Bool, ∀ t ∈ x.val.2, ∃ i : Fin x.val.1, (i.val,(f i).toNat) ∈ t

private theorem bit_eq {n : ℕ} (h : n < 2) : (decide (n = 1)).toNat = n := by
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> rfl

theorem models_iff (x : Input) : Models x ↔ SAT.Satisfiable x.val := by
  constructor
  · rintro ⟨f,ok⟩
    let g := fun i => if h : i < x.val.1 then (f ⟨i,h⟩).toNat else 0
    refine ⟨g,fun i => ?_,?_⟩
    · unfold g
      split
      · rename_i h
        exact Nat.lt_succ_of_le (Bool.toNat_le (f ⟨i,h⟩))
      · decide
    intro t ht
    obtain ⟨i,mem⟩ := ok t ht
    obtain ⟨k,hk,read⟩ := List.exists_getD_of_mem (0,2) mem
    refine ⟨⟨k,hk.trans_le (x.property t ht).1⟩,?_⟩
    change (t.getD k (0,2)).1 < x.val.1 ∧ g (t.getD k (0,2)).1 = (t.getD k (0,2)).2
    rw [read]
    exact ⟨i.isLt,by unfold g; rw [dite_eq_left i.isLt]⟩
  · rintro ⟨g,bits,ok⟩
    refine ⟨fun i => decide (g i.val = 1),?_⟩
    intro t ht
    obtain ⟨c,lt,eq⟩ := ok t ht
    have hc : c.val < t.length := by
      by_contra! ge
      rw [SAT.literal,List.getD_eq_default t (0,2) ge] at eq
      exact (bits 0).ne eq
    refine ⟨⟨(SAT.literal t c.val).1,lt⟩,?_⟩
    change ((SAT.literal t c.val).1,(decide (g (SAT.literal t c.val).1 = 1)).toNat) ∈ t
    rw [bit_eq (bits _),eq]
    exact List.mem_of_getD t (0,2) hc

noncomputable def answer (x : Input) : Bool := by
  classical
  exact decide (Models x)

theorem answer_eq (x : Input) : answer x = SAT.answer x.val := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [answer,decide_eq_true_eq,models_iff,SAT.answer_true]

def size (x : Input) := x.val.1 + x.val.2.length

theorem code_bound (x : Input) :
    csize x.val + 1 ≤ 20 * (size x + 1)^2 := by
  have row (t : SAT.Clause) (ht : t ∈ x.val.2) : csize t ≤ 3*(x.val.1+3)+4 := by
    obtain ⟨len,ok⟩ := x.property t ht
    have entry (l : ℕ × ℕ) (hl : l ∈ t) : csize l ≤ x.val.1+3 := by
      obtain ⟨i,s⟩ := ok l hl
      change csize (l.1,l.2) ≤ _
      rw [csize_prod,csize_nat,csize_nat]
      omega
    have h := (sum_map_le_of_mem entry).trans (Nat.mul_le_mul_right _ len)
    rw [csize_list]
    omega
  have total := sum_map_le_of_mem row
  change csize (x.val.1,x.val.2) + 1 ≤ _
  rw [csize_prod,csize_nat,csize_list,size]
  nlinarith

end HasseJump.Thin.ThreeSAT
