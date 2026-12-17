import HeavyThreeStrict
import SharpExtremalMinusOne

namespace StrongCliqueWeighted
variable {W : Type*} [DecidableEq W] [Fintype W]

theorem three_deficit_arithmetic (n q e : ℕ) (hn : 7 ≤ n) (hq : q+3 = n)
    (he : 2*q.choose 2 ≤ 2*e+(q*3-2)) :
    2*n.choose 2 ≤ 2*e+9*n-23 := by
  have h₁ := int_two_choose_two n
  have h₂ := int_two_choose_two q
  have hqZ : (q : ℤ)+3 = (n : ℤ) := by exact_mod_cast hq
  have hz : ((q*3-2 : ℕ) : ℤ) = (q : ℤ)*3-2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have heZ : 2*(q.choose 2 : ℤ) ≤ 2*(e : ℤ)+((q*3-2 : ℕ) : ℤ) := by exact_mod_cast he
  rw [hz] at heZ
  rw [show (q : ℤ) = (n : ℤ)-3 by omega] at h₂ heZ
  have hf : 2*(n.choose 2 : ℤ) ≤ 2*(e : ℤ)+9*(n : ℤ)-23 := by
    nlinarith only [h₁,h₂,heZ]
  have hnZ : ((2*e+9*n-23 : ℕ) : ℤ) = 2*(e : ℤ)+9*(n : ℤ)-23 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hnZ] at hf
  exact_mod_cast hf

theorem sharp_three_deficit_bound (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hHG : H ≤ G) (hStrong : StrongSelection G H)
    (M : Finset (Sym2 W)) (hM : MaxEdgeMatching H M)
    (k Δ : ℕ) (hk : 4 ≤ k) (hcap : M.card ≤ 2*k-1) (hD : 7*(k-1)-1 ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ)
    (O : MatchingOrientation M) (A : Finset {e // e ∈ M})
    (hA : A.card + 3 = 2*k-1)
    (hP : ∀ i, i ∈ A ↔ 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card)
    (hO : ∀ i, 2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.partner i))).card →
      2*k-2 ≤ ((freeVertices M).filter (H.Adj (O.root i))).card) :
    H.edgeFinset.card + (2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  classical
  let n := 2*k-1
  let q := A.card
  let Z := freeVertices M
  let I := A.image O.root
  let e := (insideEdges G.edgeFinset I).card
  have hn : 7 ≤ n := by dsimp [n]; omega
  have hqn : q+3 = n := hA
  have hc : I.card = q := Finset.card_image_of_injective _ (O.root_injective hM.1)
  have hIZ (u : W) (hu : u ∈ I) : u ∉ Z := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    intro hz
    exact (mem_freeVertices M _).mp hz i.val i.property (O.root_mem i)
  have hh (u : W) (hu : u ∈ I) : 2*k-2 ≤ (Z.filter (H.Adj u)).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    exact (hP i).mp hi
  have hlight (i : {e // e ∈ M}) (hi : i ∉ A) :
      (Z.filter (H.Adj (O.root i))).card ≤ n-2 ∧ (Z.filter (H.Adj (O.partner i))).card ≤ n-2 := by
    have hh₁ : ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.root i))).card := fun h ↦ hi ((hP i).mpr h)
    have hh₂ : ¬ 2*k-2 ≤ (Z.filter (H.Adj (O.partner i))).card := fun h ↦ hh₁ (hO i h)
    dsimp [n]
    omega
  have hbudget := light_pair_omitted_saving H M hM O A n hn hcap (by change 3 ≤ n-q; omega)
    (fun i hi ↦ (show 2 ≤ 2*k-2 by omega).trans ((hP i).mp hi)) hlight
  have hbudget' : H.edgeFinset.card + 2 ≤ (hitEdges H.edgeFinset I).card + 6*n := by
    change H.edgeFinset.card + (if n-q = 3 then 2 else n-q) ≤
      (hitEdges H.edgeFinset I).card+(n-q)*(2*n-1+(n-q-2)) at hbudget
    rw [show n-q = 3 by omega] at hbudget
    simp only [if_true] at hbudget
    have hmul : 3*(2*n-1+(3-2)) = 6*n := by omega
    simpa only [hmul] using hbudget
  have hdef : 2*n.choose 2 ≤ 2*e+9*n-23 := by
    by_cases hk4 : k = 4
    · have hsmall : I.card = 4 := by dsimp [n] at hqn; omega
      have hno' : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8 := by simpa [hk4] using hno
      have he := four_root_core_nonempty_edge G H hHG hStrong I Z hsmall hIZ
        (by simpa [hk4] using hh) hno'
      change 1 ≤ e at he
      rw [show n = 7 by dsimp [n]; omega,show (7 : ℕ).choose 2 = 21 by decide]
      omega
    · have h := heavy_three_strict_density G H hHG hStrong I Z k (by omega)
        (by dsimp [n] at hqn; omega) hIZ hh hno
      rw [hc] at h
      exact three_deficit_arithmetic n q e hn hqn h
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro s hs
    induction s using Sym2.ind with
    | h a b => exact SimpleGraph.mem_edgeFinset.mpr (hHG (SimpleGraph.mem_edgeFinset.mp hs))
  have hInc := selected_incidence_bound G H.edgeFinset I hsub Δ (fun a _ ↦ hd a)
  rw [hc] at hInc
  change (hitEdges H.edgeFinset I).card+e ≤ q*Δ at hInc
  have hD' : 7*(n-1)-2 ≤ 2*Δ := by dsimp [n]; omega
  have hhD := Nat.mul_le_mul_left 3 hD'
  have hsplit : q*Δ+3*Δ = n*Δ := by rw [← Nat.add_mul,hqn]
  change H.edgeFinset.card+n.choose 2 ≤ n*Δ
  omega

/-- Sharp upper bound at the improved cutoff, with no external matching premise. -/
theorem strong_clique_upper_next_degree (G H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hHG : H ≤ G) (hS : StrongSelection G H)
    (k Δ : ℕ) (hk : 4 ≤ k) (hD : 7*(k-1)-1 ≤ Δ)
    (hno : ¬ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2*k)
    (hd : ∀ a, G.degree a ≤ Δ) :
    H.edgeFinset.card+(2*k-1).choose 2 ≤ (2*k-1)*Δ := by
  obtain ⟨M,hM⟩ := exists_max_edge_matching H
  have hcap := PairPaths.ambient_matching_cap_large G H hHG hS M hM.1 k hk hno
  exact sharp_minus_one_from_three_deficit G H hHG hS M hM k Δ hk hcap hD hno hd
    (sharp_three_deficit_bound G H hHG hS M hM k Δ hk hcap hD hno hd)

#print axioms strong_clique_upper_next_degree
end StrongCliqueWeighted
