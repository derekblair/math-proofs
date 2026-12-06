module

public import K4D9B.C11.S
public import K4D9B.C11.D
public import K4D9B.C11.Q

/-! K4D9B.C11.All — every bank11 rep labelling `C[Q]` closes the (2,5) single-component case (native, Neon review pending). -/

@[expose] public section
namespace K4D9B.C11
open SimpleGraph KGen K4D10F K4D10S.CS K4D10M K4D9B K4D9B.L

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bool cover with `Nat.beq` (the `BEq`-instance `decide` version cost ~170 MiB of kernel memory) -/
theorem cover11B : (List.range 155).all (fun k => cut11.any (Nat.beq k) || idxD.any (Nat.beq k) || idxQ.any (Nat.beq k)) = true := by
  decide +kernel

theorem cover11 : ∀ k < 155, k ∉ cut11 → k ∈ idxD ∨ k ∈ idxQ := by
  intro k hk hv
  have h := List.all_eq_true.1 cover11B k (List.mem_range.2 hk)
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (⟨x, hx, he⟩ | ⟨x, hx, he⟩) | ⟨x, hx, he⟩ <;> obtain rfl := Nat.eq_of_beq_eq_true he
  · exact absurd hx hv
  · exact Or.inl hx
  · exact Or.inr hx

theorem close11 (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 9) (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C) (U : Finset V) (hU : U.card = 2) (Q : Finset V)
    (hQU : ∀ v ∈ Q, v ∉ U) (hQin : ∀ z ∈ C, (∀ v ∈ z, v ∉ U) → ∀ v ∈ z, v ∈ Q) {e : ℕ → V} {k : ℕ} (hk : k < 155)
    (hL : Lab 11 (edgeInducedGraph G C hC.1) Q e (bank11.getD k 0)) : C.card ≤ 42 := by
  by_cases hm : k ∈ cut11
  · exact (cut11_false G hC8 C hC hL hm).elim
  rcases cover11 k hk hm with h | h
  · exact closeD G hdeg hC8 C hC U hU Q hQU hQin hL h
  · exact closeQ G hC8 C hC U hU Q hQU hQin hL h

end K4D9B.C11
end
