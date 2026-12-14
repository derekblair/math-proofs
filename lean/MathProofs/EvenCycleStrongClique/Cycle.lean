import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Tauto

/-! A cycle of length 2k needs two distinct edges avoiding a set of k−1 vertices. -/

namespace OneChordCycle
open Finset

private theorem next_edge (n : ℕ) [NeZero n] (hn : 2 < n) (i : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i (i + 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  subst n
  exact SimpleGraph.cycleGraph_adj.mpr (Or.inr
    (sub_eq_iff_eq_add.mpr (by simp [add_comm])))

/-- A one - chord graph cannot contain a cycle of length 2k if after removing
vertices with unique neighbors, one partition class has at most k−1 members.
Only one exceptional pair is allowed outside that class in the core. -/
theorem free_of_one_chord {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (B : Finset V) (small : B.card ≤ k - 1)
    (core : V → Prop)
    (leaf_like : ∀ x y z, ¬ core x → G.Adj x y → G.Adj x z → y = z)
    (u v : V)
    (one : ∀ x y, core x → core y → x ∉ B → y ∉ B → G.Adj x y →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 2 * k := by
  classical
  let n := 2 * k
  have hn : 2 < n := by dsimp [n]; omega
  let _ : NeZero n := ⟨by omega⟩
  intro cyc
  obtain ⟨⟨f, hf⟩, inj⟩ := (SimpleGraph.cycleGraph_isContained_iff hn).mpr cyc
  change Function.Injective f at inj
  have edge (i : Fin n) : G.Adj (f i) (f (i + 1)) := hf (next_edge n hn i)
  have not_two : (1 : Fin n) + 1 ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    have vt : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
    simp only [Fin.val_add, vt, Fin.val_zero] at hv
    rw [Nat.mod_eq_of_lt (show 1 + 1 < n by omega)] at hv
    omega
  have noBack (i j : Fin n) (a : i = j + 1) (b : i + 1 = j) : False := by
    have bb : j + ((1 : Fin n) + 1) = j + 0 := by
      rw [← add_assoc, ← a, b, add_zero]
    exact not_two (add_left_cancel bb)
  have inCore (i : Fin n) : core (f i) := by
    by_contra h
    let j : Fin n := i - 1
    have ji : j + 1 = i := sub_add_cancel i 1
    have er : G.Adj (f j) (f i) := by simpa only [ji] using edge j
    have eq := leaf_like (f i) (f (i + 1)) (f j) h (edge i) er.symm
    exact noBack i j ji.symm (inj eq)
  let M : Finset (Fin n) := univ.filter fun i => f i ∈ B
  have mc : M.card ≤ k - 1 := by
    have sub : M.image f ⊆ B := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    have br := card_le_card sub
    rw [card_image_of_injective _ inj] at br
    exact br.trans small
  let e : Fin n ≃ Fin n := Equiv.addRight 1
  let S := M ∪ M.map e.symm.toEmbedding
  have sc : S.card ≤ 2 * (k - 1) := by
    change (M ∪ M.map e.symm.toEmbedding).card ≤ 2 * (k - 1)
    have z := card_union_le M (M.map e.symm.toEmbedding)
    rw [card_map] at z
    omega
  let T := (univ : Finset (Fin n)) \ S
  have tc : 1 < T.card := by
    have hcard : T.card + S.card = n := by
      rw [show T = univ \ S from rfl, card_sdiff_of_subset (subset_univ S),
        card_univ, Fintype.card_fin]
      have sl : S.card ≤ n := by simpa using card_le_univ S
      omega
    change T.card + S.card = 2 * k at hcard
    omega
  have pair : ∃ i ∈ T, ∃ j ∈ T, i ≠ j := by
    by_contra! h
    have cc := card_le_one.mpr h
    omega
  obtain ⟨i, hi, j, hj, ij⟩ := pair
  have neither (t : Fin n) (ht : t ∈ T) : f t ∉ B ∧ f (t + 1) ∉ B := by
    have h := (mem_sdiff.mp ht).2
    constructor
    · intro h'
      exact h (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h'⟩))
    · intro h'
      refine h (mem_union_right _ (mem_map.mpr ⟨e t, ?_, e.symm_apply_apply t⟩))
      exact mem_filter.mpr ⟨mem_univ _, h'⟩
  obtain ⟨il, ir⟩ := neither i hi
  obtain ⟨jl, jr⟩ := neither j hj
  rcases one _ _ (inCore i) (inCore (i + 1)) il ir (edge i) with ⟨ai, bi⟩ | ⟨ai, bi⟩ <;>
      rcases one _ _ (inCore j) (inCore (j + 1)) jl jr (edge j) with ⟨aj, bj⟩ | ⟨aj, bj⟩
  · exact ij (inj (ai.trans aj.symm))
  · exact noBack i j (inj (ai.trans bj.symm)) (inj (bi.trans aj.symm))
  · exact noBack i j (inj (ai.trans bj.symm)) (inj (bi.trans aj.symm))
  · exact ij (inj (ai.trans aj.symm))

end OneChordCycle
