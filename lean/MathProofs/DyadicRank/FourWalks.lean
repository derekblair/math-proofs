import MathProofs.DyadicRank.Fourth
import MathProofs.DyadicRank.Orbits

/-! Identify the injective part of the fourth trace with the labeled
four-cycle sum. Opposite vertices are the only possible collisions. -/
noncomputable section
namespace DyadicRank.Four
open Finset Matrix
variable {V : Type}

theorem cases_four : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

def tuple : (V × V × V × V) ≃ (ZMod 4 → V) where
  toFun t i := if i = 0 then t.1 else if i = 1 then t.2.1 else if i = 2 then t.2.2.1 else t.2.2.2
  invFun f := (f 0, f 1, f 2, f 3)
  left_inv := by
    rintro ⟨a,b,c,d⟩
    simp (config := { decide := true })
  right_inv := by
    intro f
    funext i
    rcases cases_four i with rfl|rfl|rfl|rfl <;> simp (config := { decide := true })

variable [Fintype V] [DecidableEq V]

def adjacency (N : V → List V) := adj fun x => (N x).toFinset

def walk (A : Mat V) (a b c d : V) := A a b * (A b c * (A c d * A d a))

theorem trace_eq (A : Mat V) :
    trace (A^4) = ∑ a, ∑ b, ∑ c, ∑ d, walk A a b c d := by
  rw [show A^4 = A * (A * (A*A)) by
    rw [show 4 = 2+2 from rfl, pow_add, pow_two, Matrix.mul_assoc]]
  simp only [trace, diag_apply, Matrix.mul_apply, Finset.mul_sum, walk]

theorem tuple_edges (N : V → List V) (hn : ∀ a, a ∉ N a) (a b c d : V) :
    tuple (a,b,c,d) ∈ Necklace.labeled 4 N ↔
      a ≠ c ∧ b ≠ d ∧ b ∈ N a ∧ c ∈ N b ∧ d ∈ N c ∧ a ∈ N d := by
  let f := tuple (a,b,c,d)
  have h₀ : f 0 = a := rfl
  have h₁ : f 1 = b := rfl
  have h₂ : f 2 = c := rfl
  have h₃ : f 3 = d := rfl
  rw [Necklace.labeled_iff]
  change (Function.Injective f ∧ ∀ i, f (i+1) ∈ N (f i)) ↔ _
  have e₀ : (0:ZMod 4)+1 = 1 := by decide
  have e₁ : (1:ZMod 4)+1 = 2 := by decide
  have e₂ : (2:ZMod 4)+1 = 3 := by decide
  have e₃ : (3:ZMod 4)+1 = 0 := by decide
  constructor
  · rintro ⟨hi,he⟩
    refine ⟨h₀ ▸ h₂ ▸ hi.ne (by decide : (0:ZMod 4) ≠ 2),
      h₁ ▸ h₃ ▸ hi.ne (by decide : (1:ZMod 4) ≠ 3), ?_, ?_, ?_, ?_⟩
    · exact he 0
    · exact he 1
    · exact he 2
    · exact he 3
  · rintro ⟨hac,hbd,hab,hbc,hcd,hda⟩
    have ne (x y : V) (h : y ∈ N x) : x ≠ y := fun e => hn x (e ▸ h)
    have h₄ := ne _ _ hab
    have h₅ := ne _ _ hbc
    have h₆ := ne _ _ hcd
    have h₇ := ne _ _ hda
    constructor
    · intro i j h
      rcases cases_four i with rfl|rfl|rfl|rfl <;>
        rcases cases_four j with rfl|rfl|rfl|rfl <;>
        simp only [h₀,h₁,h₂,h₃] at h <;> first | rfl | contradiction | exact (by symm at h; contradiction)
    · intro i
      rcases cases_four i with rfl|rfl|rfl|rfl <;> simp only [e₀,e₁,e₂,e₃,h₀,h₁,h₂,h₃] <;> assumption

open scoped Classical in
theorem injective_sum (N : V → List V) (hn : ∀ a, a ∉ N a) :
    ((Necklace.labeled 4 N).card : ℚ) =
      ∑ a, ∑ b, ∑ c, ∑ d, if a = c ∨ b = d then 0 else walk (adjacency N) a b c d := by
  have he : ((Necklace.labeled 4 N).card : ℚ) =
      ∑ f, if f ∈ Necklace.labeled 4 N then (1:ℚ) else 0 := by simp
  rw [he, ← Equiv.sum_comp (tuple (V := V)), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  simp only [tuple_edges N hn]
  simp only [walk, adjacency, adj, of_apply, List.mem_toFinset]
  by_cases h : a = c ∨ b = d
  · rcases h with h|h <;> simp [h]
  push Not at h
  simp [h.1, h.2, ite_and]
  split_ifs <;> rfl

end DyadicRank.Four
