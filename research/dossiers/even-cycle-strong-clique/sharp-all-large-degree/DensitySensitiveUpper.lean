import DensitySensitiveLightBudget

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Uniform arithmetic identity behind the missing-core-sensitive
cutoff. No estimate for the number of missing edges is used. -/
theorem density_sensitive_choose_identity (n q l : ℕ) (h : q+l=n)
    (hl : 2 ≤ l) :
    l*(2*n-1+(l-2))+n.choose 2 = l*(3*(n-1))+q.choose 2+l.choose 2 := by
  have hn : 1 ≤ n := by omega
  have h2n : 1 ≤ 2*n := by omega
  have hN := int_two_choose_two n
  have hQ := int_two_choose_two q
  have hL := int_two_choose_two l
  have hq : (q : ℤ)+(l : ℤ)=n := by exact_mod_cast h
  have h' : (l : ℤ)*(((2*n-1 : ℕ) : ℤ)+((l-2 : ℕ) : ℤ))+(n.choose 2 : ℤ) =
      (l : ℤ)*(3*((n-1 : ℕ) : ℤ))+(q.choose 2 : ℤ)+(l.choose 2 : ℤ) := by
    push_cast [Nat.cast_sub hn,Nat.cast_sub h2n,Nat.cast_sub hl]
    rw [←hq] at hN ⊢
    ring_nf at hN hQ hL ⊢
    linarith only [hN,hQ,hL]
  exact_mod_cast h'

/-- Exact sufficient budget involving the actual missing edges among
the heavy roots. The host need not be assumed cycle-free here. -/
theorem density_sensitive_upper (G H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hHG : H ≤ G)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M) (O : MatchingOrientation M)
    (A : Finset {e // e ∈ M}) (n Δ : ℕ) (hn : 7 ≤ n) (hMn : M.card ≤ n)
    (hl : 4 ≤ n-A.card) (hd : ∀ a, G.degree a ≤ Δ)
    (hheavy : ∀ i ∈ A, 2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hlight : ∀ i ∉ A, ((freeVertices M).filter (H.Adj (O.root i))).card ≤ n-2 ∧
      ((freeVertices M).filter (H.Adj (O.partner i))).card ≤ n-2)
    (hSlack : (n-A.card)*(3*(n-1))+(insideEdges Gᶜ.edgeFinset (A.image O.root)).card+
      (if 2 ≤ A.card then 1 else 6) ≤ (n-A.card)*Δ) :
    H.edgeFinset.card+n.choose 2 ≤ n*Δ := by
  classical
  let I := A.image O.root
  let q := A.card
  let l := n-q
  have hIC : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hq : q ≤ M.card := by simpa [q] using Finset.card_le_card (Finset.subset_univ A)
  have hqn : q+l=n := by dsimp [l]; omega
  have hId := density_sensitive_choose_identity n q l hqn (by omega)
  have hsum := inside_compl_add_inside G I
  rw [hIC] at hsum
  have hs := density_sensitive_light_budget H M hM O A n hn hMn hl hheavy hlight
  change H.edgeFinset.card + l.choose 2 ≤ (hitEdges H.edgeFinset I).card +
    l*(2*n-1+(l-2)) + (if 2 ≤ q then 1 else 6) at hs
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro s hs
    induction s using Sym2.ind with
    | h a b => exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp hs))
  have hInc := selected_incidence_bound G H.edgeFinset I hsub Δ (fun a _ ↦ hd a)
  rw [hIC] at hInc
  have hSplit : q*Δ+l*Δ=n*Δ := by rw [←Nat.add_mul,hqn]
  change l*(3*(n-1))+(insideEdges Gᶜ.edgeFinset I).card+(if 2 ≤ q then 1 else 6) ≤ l*Δ at hSlack
  omega

#print axioms density_sensitive_choose_identity
#print axioms density_sensitive_upper
end StrongCliqueWeighted
