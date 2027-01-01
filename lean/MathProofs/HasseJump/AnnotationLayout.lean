import MathProofs.HasseJump.AnnotationLedger

/-! # A fixed set of addresses for all prefixes

At a shorter prefix some coefficients can increase. For address allocation
we need only the comparison with the empty prefix. Evaluation at a point
gives the coefficient, including zero for a missing key.
-/

namespace HasseJump.Clique.Verifier.Sparse.Ledger
open Finset

variable {A B I : Type} {a : Ledger A} {b : Ledger B}

def Dominated (a : Ledger A) : Prop := ∀ p f, a.eval p f ≤ a.eval [] f

theorem dominated_literal [Fintype I] [DecidableEq A] (n : ℕ) (bits : I → List Bool)
    (val : I → A) : (literal n bits val).Dominated := by
  intro p f
  rw [eval_literal,eval_literal]
  apply sum_le_sum
  intro i _
  rw [fits,if_pos rfl]
  split
  · exact le_rfl
  · exact Nat.zero_le _

theorem Dominated.map [DecidableEq B] (h : a.Dominated) (g : A → B) :
    (a.map g).Dominated := by
  intro p f
  rw [eval_map,eval_map]
  exact h _ _

theorem Dominated.prod [DecidableEq A] [DecidableEq B] (h : a.Dominated) (k : b.Dominated) :
    (a.prod b).Dominated := by
  intro p f
  rw [eval_prod,eval_prod,List.drop_nil]
  refine le_trans ?_ (h p (fun x => b.eval [] (fun y => f (x,y))))
  apply sum_le_sum
  intro x _
  exact Nat.mul_le_mul_left _ (k _ _)

variable [DecidableEq A]

noncomputable def layout (a : Ledger A) : List A := ((a.query []).image Prod.fst).toList

theorem layout_length (a : Ledger A) : a.layout.length = (a.query []).card := by
  rw [layout,length_toList,card_image_of_injOn (a.unique [])]

def coeff (a : Ledger A) (p : List Bool) (u : A) :=
  a.eval p fun x => if x = u then 1 else 0

theorem coeff_pos (a : Ledger A) (p : List Bool) (u : A) :
    0 < a.coeff p u ↔ u ∈ (a.query p).image Prod.fst := by
  constructor
  · intro pos
    by_contra absent
    have zero : a.coeff p u = 0 := by
      apply sum_eq_zero
      intro x hx
      have ne : x.1 ≠ u := fun e => absent (mem_image.mpr ⟨x,hx,e⟩)
      simp only [ite_eq_right ne,mul_zero]
    exact (ne_of_gt pos) zero
  · intro mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    have le : x.2 * (if x.1 = x.1 then 1 else 0) ≤ a.coeff p x.1 :=
      single_le_sum (f := fun y : A × ℕ => y.2 * (if y.1 = x.1 then 1 else 0))
        (fun _ _ => Nat.zero_le _) hx
    rw [if_pos rfl,mul_one] at le
    exact (a.positive _ _ hx).trans_le le

theorem mem_layout (a : Ledger A) (u : A) : u ∈ a.layout ↔ 0 < a.coeff [] u := by
  rw [layout,mem_toList,coeff_pos]

theorem Dominated.covers (h : a.Dominated) {p : List Bool} {x : A × ℕ}
    (hx : x ∈ a.query p) : x.1 ∈ a.layout := by
  rw [mem_layout]
  exact ((coeff_pos a p x.1).mpr (mem_image_of_mem Prod.fst hx)).trans_le (h p _)

theorem Dominated.expand (h : a.Dominated) (p : List Bool) (f : A → ℕ) :
    (a.layout.map fun u => a.coeff p u * f u).sum = a.eval p f := by
  rw [layout,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  simp only [coeff,eval,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have mem : x.1 ∈ (a.query []).image Prod.fst := mem_toList.mp (h.covers hx)
  rw [sum_eq_single_of_mem x.1 mem]
  · rw [if_pos rfl,mul_one]
  · intro y _ ne
    rw [if_neg (Ne.symm ne),mul_zero,zero_mul]

variable [DecidableEq B]

theorem coeff_prod (a : Ledger A) (b : Ledger B) (p : List Bool) (u : A × B) :
    (a.prod b).coeff p u = a.coeff p u.1 * b.coeff (p.drop a.width) u.2 := by
  obtain ⟨v,w⟩ := u
  rw [coeff,eval_prod]
  simp only [coeff,eval,sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases e : x.1 = v
  · simp [e]
  · simp [e]

theorem prod_layout (a : Ledger A) (b : Ledger B) (u : A × B) :
    u ∈ (a.prod b).layout ↔ u.1 ∈ a.layout ∧ u.2 ∈ b.layout := by
  rw [mem_layout,coeff_prod,List.drop_nil,mem_layout,mem_layout]
  by_cases e : a.coeff [] u.1 = 0
  · simp [e]
  by_cases f : b.coeff [] u.2 = 0
  · simp [f]
  exact iff_of_true (Nat.mul_pos (Nat.pos_of_ne_zero e) (Nat.pos_of_ne_zero f))
    ⟨Nat.pos_of_ne_zero e,Nat.pos_of_ne_zero f⟩

end HasseJump.Clique.Verifier.Sparse.Ledger
