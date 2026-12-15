import MathProofs.Erdos86.Barriers.Statements

/-!
# WEIGHT-BLOCKS.md: the exact single-block maximum `(n + 1) 2^{n-2}`

We prove `WeightBlocks_singleBlockExact`: for `n ≥ 2`, the largest square-free single-block
Hamming-weight description of `Q_n` has exactly `(n + 1) 2^{n-2}` edges.

*Upper bound.* With one block, direction `i` selects its edges by a rule `a_i(k)` of the lower
weight `k`, so it has `Σ_k C(n-1,k) a_i(k) = Σ_{k ≤ n-2} C(n-2,k) (a_i(k) + a_i(k+1))` edges
(Pascal). Two directions selecting both `k` and `k + 1` would make every square on them with a
weight-`k` lower corner full, so at most one direction does; hence
`Σ_i (a_i(k) + a_i(k+1)) ≤ n + 1` and the total is at most `(n + 1) 2^{n-2}`.

*Construction.* One direction complete, every other direction keeps the edges with even lower
weight.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

variable {n : ℕ}

/-- With the single-block partition the block-weight vector is the constant `|x|`. -/
theorem blockWeights_single (x : Finset (Fin n)) :
    blockWeights (fun _ : Fin n => (0 : Fin 1)) x = fun _ => x.card := by
  funext β
  have hβ : β = 0 := Subsingleton.elim _ _
  subst hβ
  simp [blockWeights]

/-- The upper bound for square-free single-block descriptions. -/
theorem singleBlock_card_le (hn : 2 ≤ n) (H : Finset (Fin n × Finset (Fin n)))
    (hH : IsBlockWeightDescription (fun _ : Fin n => (0 : Fin 1)) H) (hsf : SquareFree H) :
    H.card ≤ (n + 1) * 2 ^ (n - 2) := by
  classical
  obtain ⟨hsub, hg⟩ := hH
  choose g hg using hg
  let a : Fin n → ℕ → Prop := fun i k => g i (fun _ => k)
  have key : ∀ i x, i ∉ x → ((i, x) ∈ H ↔ a i x.card) := by
    intro i x hx
    rw [hg i x hx, blockWeights_single]
  have hdir : ∀ i, (univ.filter (fun x : Finset (Fin n) => (i, x) ∈ H)).card =
      ∑ k ∈ range n, if a i k then (n - 1).choose k else 0 := by
    intro i
    rw [← card_dir_weight i (a i)]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      have hxi : i ∉ x := mem_cubeEdges.1 (hsub hx)
      exact ⟨hxi, (key i x hxi).1 hx⟩
    · rintro ⟨hxi, hax⟩
      exact (key i x hxi).2 hax
  have hone : ∀ k, k + 2 ≤ n → (univ.filter (fun i => a i k ∧ a i (k + 1))).card ≤ 1 := by
    intro k hk
    rw [card_le_one]
    intro i hi j hj
    by_contra hij
    simp only [mem_filter, mem_univ, true_and] at hi hj
    have hcard : k ≤ ((univ.erase i).erase j).card := by
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩), card_univ_erase]
      omega
    obtain ⟨x, hxs, hxk⟩ := exists_subset_card_eq hcard
    have hxi : i ∉ x := fun h => by
      have := hxs h
      simp at this
    have hxj : j ∉ x := fun h => by
      have := hxs h
      simp at this
    apply hsf i j x hij hxi hxj
    have hj' : j ∉ insert i x := by simp [Ne.symm hij, hxj]
    have hi' : i ∉ insert j x := by simp [hij, hxi]
    refine ⟨(key i x hxi).2 (hxk ▸ hi.1), (key j x hxj).2 (hxk ▸ hj.1), ?_, ?_⟩
    · rw [key j _ hj', card_insert_of_notMem hxi, hxk]
      exact hj.2
    · rw [key i _ hi', card_insert_of_notMem hxj, hxk]
      exact hi.2
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  have hinner : ∀ k ∈ range (t + 1),
      ∑ i : Fin (t + 2), ((if a i k then 1 else 0) + (if a i (k + 1) then 1 else 0)) ≤ t + 3 := by
    intro k hk
    have h1 : ∀ i : Fin (t + 2), (if a i k then 1 else 0) + (if a i (k + 1) then 1 else 0) ≤
        1 + (if a i k ∧ a i (k + 1) then 1 else 0) := by
      intro i
      by_cases h₁ : a i k <;> by_cases h₂ : a i (k + 1) <;> simp [h₁, h₂]
    have h2 := hone k (by simp at hk; omega)
    calc ∑ i : Fin (t + 2), ((if a i k then 1 else 0) + (if a i (k + 1) then 1 else 0))
        ≤ ∑ i : Fin (t + 2), (1 + if a i k ∧ a i (k + 1) then 1 else 0) :=
          sum_le_sum (fun i _ => h1 i)
      _ = (t + 2) + (univ.filter (fun i => a i k ∧ a i (k + 1))).card := by
          rw [sum_add_distrib, sum_boole]
          simp
      _ ≤ t + 3 := by omega
  rw [card_eq_sum_dir]
  simp_rw [hdir]
  calc ∑ i : Fin (t + 2), ∑ k ∈ range (t + 2), (if a i k then (t + 2 - 1).choose k else 0)
      = ∑ i : Fin (t + 2), ∑ k ∈ range (t + 2), (t + 1).choose k * (if a i k then 1 else 0) := by
        refine sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => ?_))
        split_ifs <;> simp
    _ = ∑ i : Fin (t + 2), ∑ k ∈ range (t + 1),
          t.choose k * ((if a i k then 1 else 0) + (if a i (k + 1) then 1 else 0)) := by
        refine sum_congr rfl (fun i _ => ?_)
        exact pascal_sum t _
    _ = ∑ k ∈ range (t + 1), t.choose k *
          ∑ i : Fin (t + 2), ((if a i k then 1 else 0) + (if a i (k + 1) then 1 else 0)) := by
        rw [sum_comm]
        refine sum_congr rfl (fun k _ => ?_)
        rw [mul_sum]
    _ ≤ ∑ k ∈ range (t + 1), t.choose k * (t + 3) :=
        sum_le_sum (fun k hk => Nat.mul_le_mul_left _ (hinner k hk))
    _ = (t + 2 + 1) * 2 ^ (t + 2 - 2) := by
        rw [← sum_mul, Nat.sum_range_choose]
        simp only [Nat.add_sub_cancel]
        ring

/-- The extremal single-block description: direction `i₀` is complete and every other direction
keeps exactly the edges whose lower endpoint has even weight. -/
def extremalDescription (n : ℕ) (i₀ : Fin n) : Finset (Fin n × Finset (Fin n)) :=
  (cubeEdges n).filter (fun e => e.1 = i₀ ∨ e.2.card % 2 = 0)

theorem extremalDescription_isDescription (i₀ : Fin n) :
    IsBlockWeightDescription (fun _ : Fin n => (0 : Fin 1)) (extremalDescription n i₀) := by
  refine ⟨filter_subset _ _, fun i => ⟨fun w => i = i₀ ∨ w 0 % 2 = 0, fun x hx => ?_⟩⟩
  rw [blockWeights_single]
  simp [extremalDescription, hx]

theorem extremalDescription_squareFree (i₀ : Fin n) :
    SquareFree (extremalDescription n i₀) := by
  intro i j x hij hi hj ⟨h1, h2, h3, h4⟩
  simp only [extremalDescription, mem_filter, mem_cubeEdges] at h1 h2 h3 h4
  rw [card_insert_of_notMem hi] at h3
  rw [card_insert_of_notMem hj] at h4
  have hi0 : i = i₀ := by
    rcases h1.2 with h | h
    · exact h
    · rcases h4.2 with h' | h'
      · exact h'
      · omega
  have hj0 : j = i₀ := by
    rcases h2.2 with h | h
    · exact h
    · rcases h3.2 with h' | h'
      · exact h'
      · omega
  exact hij (hi0.trans hj0.symm)

theorem extremalDescription_card (t : ℕ) (i₀ : Fin (t + 2)) :
    (extremalDescription (t + 2) i₀).card = (t + 2 + 1) * 2 ^ (t + 2 - 2) := by
  classical
  have hdir : ∀ i : Fin (t + 2),
      (univ.filter (fun x : Finset (Fin (t + 2)) => (i, x) ∈ extremalDescription (t + 2) i₀)).card
        = 2 ^ t + if i = i₀ then 2 ^ t else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      have : (univ.filter (fun x : Finset (Fin (t + 2)) =>
          (i, x) ∈ extremalDescription (t + 2) i)) =
          univ.filter (fun x : Finset (Fin (t + 2)) => i ∉ x) := by
        ext x
        simp [extremalDescription]
      rw [this, card_filter_not_mem]
      simp [pow_succ]
      ring
    · have : (univ.filter (fun x : Finset (Fin (t + 2)) =>
          (i, x) ∈ extremalDescription (t + 2) i₀)) =
          univ.filter (fun x : Finset (Fin (t + 2)) => i ∉ x ∧ x.card % 2 = 0) := by
        ext x
        simp [extremalDescription, hi]
      rw [this, card_dir_weight i (fun k => k % 2 = 0)]
      simp only [hi, ite_false, add_zero]
      calc ∑ k ∈ range (t + 2), (if k % 2 = 0 then (t + 2 - 1).choose k else 0)
          = ∑ k ∈ range (t + 2), (t + 1).choose k * (if k % 2 = 0 then 1 else 0) := by
            refine sum_congr rfl (fun k _ => ?_)
            split_ifs <;> simp
        _ = ∑ k ∈ range (t + 1), t.choose k *
              ((if k % 2 = 0 then 1 else 0) + (if (k + 1) % 2 = 0 then 1 else 0)) :=
            pascal_sum t _
        _ = ∑ k ∈ range (t + 1), t.choose k := by
            refine sum_congr rfl (fun k _ => ?_)
            have : (if k % 2 = 0 then 1 else 0) + (if (k + 1) % 2 = 0 then 1 else 0) = 1 := by
              split_ifs <;> omega
            rw [this, mul_one]
        _ = 2 ^ t := Nat.sum_range_choose t
  rw [card_eq_sum_dir]
  simp_rw [hdir]
  rw [sum_add_distrib, sum_ite_eq']
  simp
  ring

/-- **WEIGHT-BLOCKS.md**: with a single block, the exact maximum edge count of a square-free
block Hamming-weight description of `Q_n` is `(n + 1) 2^{n-2}` for `n ≥ 2`. -/
theorem weightBlocks_singleBlockExact : WeightBlocks_singleBlockExact := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  refine ⟨⟨extremalDescription (t + 2) ⟨0, by omega⟩,
    extremalDescription_isDescription _, extremalDescription_squareFree _,
    extremalDescription_card t _⟩, ?_⟩
  rintro c ⟨H, hH, hsf, rfl⟩
  exact singleBlock_card_le hn H hH hsf

end MathProofs.Erdos86.Barriers
