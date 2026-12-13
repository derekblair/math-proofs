import MathProofs.Erdos86.Barriers.WeightBlocksExact
import Mathlib.Algebra.Order.Chebyshev

/-!
# WEIGHT-BLOCKS.md: the density bound for block Hamming-weight descriptions

We prove `WeightBlocks_density`: if `H` is a block Hamming-weight description of `Q_n` with `b`
blocks and `G ⊆ Q_n` is square-free, then `ρ(H) ≤ 1/2 + b/(2n) + √δ` with
`δ = |E(H) \ E(G)| / (n 2^{n-1})`.

Following WEIGHT-BLOCKS.md, fix a block `I` of size `s ≥ 2`. Slicing the cube by the assignment
`σ` outside `I` and the weight `k` inside it, direction `i ∈ I` selects its edges by a bit
`a_i(σ, k)`, so by Pascal it has `Σ_{σ,k} C(s-2,k) (a_i(σ,k) + a_i(σ,k+1))` edges. If `p(σ,k)`
directions select both `k` and `k + 1`, the sum over `i ∈ I` is at most
`Σ C(s-2,k) (s + p(σ,k))`. Every ordered pair of such directions, with every weight-`k` corner
avoiding both, spans a full square of `H`, which contains an edge of `H \ G`; encoding these by
that edge, the other direction and an orientation bit gives `Σ C(s-2,k) p (p - 1) ≤ 2 s R_I`.
Cauchy–Schwarz over the `2^{n-2}` weighted cells bounds the block by
`(s + 1) 2^{n-2} + √(2^{n-1} s R_I)`; singleton blocks have at most `2^{n-1}` edges. Summing over
blocks with Cauchy–Schwarz again and dividing by `n 2^{n-1}` gives the theorem. (The constant `s`
in place of the notes' `s - 1` is harmless since `Σ s = n`.)

The notes' "In particular" sequence statement, `WeightBlocks_approximate`, follows from the
per-graph bound `ρ(G) ≤ ρ(H) + |E(G) \ E(H)| / (n 2^{n-1})`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

section Slicing

variable {n : ℕ}

/-- Slicing the cube by a set `I` of directions: subsets of `Iᶜ ∪ J` (`J ⊆ I`) are counted by
their part outside `I` and the size of their part inside `I`. -/
theorem sum_slice (I J : Finset (Fin n)) (hJ : J ⊆ I) (F : Finset (Fin n) → ℕ → ℕ) :
    ∑ x ∈ (Iᶜ ∪ J).powerset, F (x \ I) (x ∩ I).card =
      ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (J.card + 1), J.card.choose k * F σ k := by
  calc ∑ x ∈ (Iᶜ ∪ J).powerset, F (x \ I) (x ∩ I).card
      = ∑ c ∈ Iᶜ.powerset ×ˢ J.powerset, F c.1 c.2.card := by
        apply sum_nbij' (fun x => (x \ I, x ∩ I)) (fun c => c.1 ∪ c.2)
        · intro x hx
          rw [mem_powerset] at hx
          refine mem_product.2 ⟨mem_powerset.2 fun a ha => ?_, mem_powerset.2 fun a ha => ?_⟩
          · exact mem_compl.2 (mem_sdiff.1 ha).2
          · obtain ⟨hax, haI⟩ := mem_inter.1 ha
            rcases mem_union.1 (hx hax) with h | h
            · exact absurd haI (mem_compl.1 h)
            · exact h
        · intro c hc
          obtain ⟨h1, h2⟩ := mem_product.1 hc
          exact mem_powerset.2 (union_subset_union (mem_powerset.1 h1) (mem_powerset.1 h2))
        · intro x _
          exact sdiff_union_inter x I
        · intro c hc
          obtain ⟨h1, h2⟩ := mem_product.1 hc
          have h1' := mem_powerset.1 h1
          have h2' := mem_powerset.1 h2
          ext a
          · simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨ha | ha, haI⟩
              · exact ha
              · exact absurd (hJ (h2' ha)) haI
            · intro ha
              exact ⟨Or.inl ha, mem_compl.1 (h1' ha)⟩
          · simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨ha | ha, haI⟩
              · exact absurd haI (mem_compl.1 (h1' ha))
              · exact ha
            · intro ha
              exact ⟨Or.inr ha, hJ (h2' ha)⟩
        · intro x _
          rfl
    _ = ∑ σ ∈ Iᶜ.powerset, ∑ y ∈ J.powerset, F σ y.card := sum_product _ _ _
    _ = ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (J.card + 1), J.card.choose k * F σ k := by
        refine sum_congr rfl (fun σ _ => ?_)
        have := sum_powerset_apply_card (fun k => F σ k) (x := J)
        simpa only [smul_eq_mul] using this

/-- The directions of block `β`. -/
def blockOf {b : ℕ} (blk : Fin n → Fin b) (β : Fin b) : Finset (Fin n) :=
  univ.filter (fun j => blk j = β)

/-- The block-weight vector of a vertex with part `σ` outside block `β` and weight `k` inside. -/
def sliceWeights {b : ℕ} (blk : Fin n → Fin b) (β : Fin b) (σ : Finset (Fin n)) (k : ℕ) :
    Fin b → ℕ :=
  fun β' => if β' = β then k else (σ.filter (fun j => blk j = β')).card

theorem blockWeights_eq_slice {b : ℕ} (blk : Fin n → Fin b) (β : Fin b) (x : Finset (Fin n)) :
    blockWeights blk x =
      sliceWeights blk β (x \ blockOf blk β) (x ∩ blockOf blk β).card := by
  funext β'
  simp only [blockWeights, sliceWeights]
  split_ifs with h
  · subst h
    congr 1
    ext j
    simp [blockOf]
  · congr 1
    ext j
    simp only [mem_filter, mem_sdiff, blockOf, mem_univ, true_and]
    constructor
    · rintro ⟨hj, hb⟩
      exact ⟨⟨hj, fun h' => h (hb.symm.trans h')⟩, hb⟩
    · rintro ⟨⟨hj, _⟩, hb⟩
      exact ⟨hj, hb⟩

/-- The counting core of a block of size `t + 2 ≥ 2`, for arbitrary selection bits
`a i σ k`. -/
theorem block_count_le {I : Finset (Fin n)} {t : ℕ} (hI : I.card = t + 2)
    (a : Fin n → Finset (Fin n) → ℕ → Prop) [∀ i σ k, Decidable (a i σ k)] :
    ∃ Q : ℕ,
      (∑ i ∈ I, ∑ x ∈ (univ.erase i).powerset, if a i (x \ I) (x ∩ I).card then 1 else 0)
        ≤ (t + 3) * 2 ^ (n - 2) + Q ∧
      Q ^ 2 ≤ 2 ^ (n - 2) * ∑ ij ∈ I.offDiag, ∑ x ∈ (Iᶜ ∪ (I.erase ij.1).erase ij.2).powerset,
        (if (a ij.1 (x \ I) (x ∩ I).card ∧ a ij.1 (x \ I) ((x ∩ I).card + 1)) ∧
            (a ij.2 (x \ I) (x ∩ I).card ∧ a ij.2 (x \ I) ((x ∩ I).card + 1)) then 1 else 0) := by
  classical
  have hIn : t + 2 ≤ n := by
    have := card_le_univ I
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ : ∃ u₁ ∈ I, ∃ u₂ ∈ I, u₁ ≠ u₂ :=
    one_lt_card.1 (by omega)
  have hJ₂I : (I.erase u₁).erase u₂ ⊆ I := (erase_subset _ _).trans (erase_subset _ _)
  have hJcard : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ((I.erase i).erase j).card = t := by
    intro i hi j hj hij
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hj⟩), card_erase_of_mem hi, hI]
    rfl
  have hZc : (Iᶜ ∪ (I.erase u₁).erase u₂).powerset.card = 2 ^ (n - 2) := by
    rw [card_powerset, card_union_of_disjoint (disjoint_compl_left.mono_right hJ₂I), card_compl,
      Fintype.card_fin, hJcard u₁ hu₁ u₂ hu₂ hu, hI]
    congr 1
    omega
  -- the number of directions selecting both `k` and `k + 1`
  let P : Finset (Fin n) → ℕ → ℕ := fun σ k => (I.filter (fun i => a i σ k ∧ a i σ (k + 1))).card
  -- per-direction slicing and Pascal
  have hdir : ∀ i ∈ I, (∑ x ∈ (univ.erase i).powerset, if a i (x \ I) (x ∩ I).card then 1 else 0) =
      ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (t + 1), t.choose k *
        ((if a i σ k then 1 else 0) + (if a i σ (k + 1) then 1 else 0)) := by
    intro i hi
    have hU : (univ : Finset (Fin n)).erase i = Iᶜ ∪ I.erase i := by
      ext j
      simp only [mem_erase, mem_univ, and_true, mem_union, mem_compl]
      by_cases hj : j ∈ I
      · simp [hj]
      · simp only [hj, not_false_eq_true, true_or, iff_true]
        rintro rfl
        exact hj hi
    have hc : (I.erase i).card = t + 1 := by rw [card_erase_of_mem hi, hI]; rfl
    rw [hU, sum_slice I (I.erase i) (erase_subset _ _) (fun σ k => if a i σ k then 1 else 0), hc]
    exact sum_congr rfl (fun σ _ => pascal_sum t (fun k => if a i σ k then 1 else 0))
  have hstep : ∀ σ k, (∑ i ∈ I, ((if a i σ k then 1 else 0) + (if a i σ (k + 1) then 1 else 0)))
      ≤ (t + 2) + P σ k := by
    intro σ k
    calc _ ≤ ∑ i ∈ I, (1 + if a i σ k ∧ a i σ (k + 1) then 1 else 0) := by
          apply sum_le_sum
          intro i _
          by_cases h1 : a i σ k <;> by_cases h2 : a i σ (k + 1) <;> simp [h1, h2]
      _ = (t + 2) + P σ k := by
          rw [sum_add_distrib, sum_boole]
          simp [hI, P]
  -- the cells, indexed by subsets of `Iᶜ ∪ (I \ {u₁, u₂})`
  have hcells : ∀ F : Finset (Fin n) → ℕ → ℕ,
      ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (t + 1), t.choose k * F σ k =
        ∑ z ∈ (Iᶜ ∪ (I.erase u₁).erase u₂).powerset, F (z \ I) (z ∩ I).card := by
    intro F
    rw [sum_slice I _ hJ₂I F, hJcard u₁ hu₁ u₂ hu₂ hu]
  refine ⟨∑ z ∈ (Iᶜ ∪ (I.erase u₁).erase u₂).powerset, (P (z \ I) (z ∩ I).card - 1), ?_, ?_⟩
  · calc (∑ i ∈ I, ∑ x ∈ (univ.erase i).powerset, if a i (x \ I) (x ∩ I).card then 1 else 0)
        = ∑ i ∈ I, ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (t + 1), t.choose k *
            ((if a i σ k then 1 else 0) + (if a i σ (k + 1) then 1 else 0)) := sum_congr rfl hdir
      _ = ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (t + 1), t.choose k *
            ∑ i ∈ I, ((if a i σ k then 1 else 0) + (if a i σ (k + 1) then 1 else 0)) := by
          rw [sum_comm]
          refine sum_congr rfl (fun σ _ => ?_)
          rw [sum_comm]
          refine sum_congr rfl (fun k _ => ?_)
          rw [mul_sum]
      _ ≤ ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (t + 1), t.choose k * ((t + 2) + P σ k) :=
          sum_le_sum fun σ _ => sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hstep σ k)
      _ = ∑ z ∈ (Iᶜ ∪ (I.erase u₁).erase u₂).powerset, ((t + 2) + P (z \ I) (z ∩ I).card) :=
          hcells (fun σ k => (t + 2) + P σ k)
      _ ≤ ∑ z ∈ (Iᶜ ∪ (I.erase u₁).erase u₂).powerset,
            ((t + 3) + (P (z \ I) (z ∩ I).card - 1)) := by
          apply sum_le_sum
          intro z _
          omega
      _ = (t + 3) * 2 ^ (n - 2) +
            ∑ z ∈ (Iᶜ ∪ (I.erase u₁).erase u₂).powerset, (P (z \ I) (z ∩ I).card - 1) := by
          rw [sum_add_distrib, sum_const, hZc, smul_eq_mul, mul_comm]
  · have hcs := sq_sum_le_card_mul_sum_sq (s := (Iᶜ ∪ (I.erase u₁).erase u₂).powerset)
      (f := fun z => P (z \ I) (z ∩ I).card - 1)
    rw [hZc] at hcs
    refine hcs.trans (Nat.mul_le_mul_left _ ?_)
    -- `(p - 1)² ≤ p (p - 1) = #offDiag`, then unslice per ordered pair
    have hoff : ∀ σ k, P σ k * P σ k - P σ k =
        ∑ ij ∈ I.offDiag, (if (a ij.1 σ k ∧ a ij.1 σ (k + 1)) ∧ (a ij.2 σ k ∧ a ij.2 σ (k + 1))
          then 1 else 0) := by
      intro σ k
      rw [← offDiag_card, sum_boole]
      simp only [Nat.cast_id]
      congr 1
      ext ij
      simp only [mem_offDiag, mem_filter]
      tauto
    calc ∑ z ∈ (Iᶜ ∪ (I.erase u₁).erase u₂).powerset, (P (z \ I) (z ∩ I).card - 1) ^ 2
        ≤ ∑ z ∈ (Iᶜ ∪ (I.erase u₁).erase u₂).powerset,
            (P (z \ I) (z ∩ I).card * P (z \ I) (z ∩ I).card - P (z \ I) (z ∩ I).card) := by
          apply sum_le_sum
          intro z _
          have h1 : (P (z \ I) (z ∩ I).card - 1) ^ 2 ≤
              P (z \ I) (z ∩ I).card * (P (z \ I) (z ∩ I).card - 1) := by
            rw [sq]
            exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          rw [Nat.mul_sub_one] at h1
          exact h1
      _ = ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (t + 1), t.choose k * (P σ k * P σ k - P σ k) :=
          (hcells (fun σ k => P σ k * P σ k - P σ k)).symm
      _ = ∑ ij ∈ I.offDiag, ∑ σ ∈ Iᶜ.powerset, ∑ k ∈ range (t + 1), t.choose k *
            (if (a ij.1 σ k ∧ a ij.1 σ (k + 1)) ∧ (a ij.2 σ k ∧ a ij.2 σ (k + 1))
              then 1 else 0) := by
          have e1 : ∀ σ, (∑ k ∈ range (t + 1), t.choose k * (P σ k * P σ k - P σ k)) =
              ∑ ij ∈ I.offDiag, ∑ k ∈ range (t + 1), t.choose k *
                (if (a ij.1 σ k ∧ a ij.1 σ (k + 1)) ∧ (a ij.2 σ k ∧ a ij.2 σ (k + 1))
                  then 1 else 0) := by
            intro σ
            simp_rw [hoff, mul_sum]
            exact sum_comm
          rw [sum_congr rfl (fun σ _ => e1 σ)]
          exact sum_comm
      _ = ∑ ij ∈ I.offDiag, ∑ x ∈ (Iᶜ ∪ (I.erase ij.1).erase ij.2).powerset,
            (if (a ij.1 (x \ I) (x ∩ I).card ∧ a ij.1 (x \ I) ((x ∩ I).card + 1)) ∧
              (a ij.2 (x \ I) (x ∩ I).card ∧ a ij.2 (x \ I) ((x ∩ I).card + 1)) then 1 else 0) := by
          refine sum_congr rfl (fun ij hij => ?_)
          obtain ⟨hi, hj, hne⟩ := mem_offDiag.1 hij
          rw [sum_slice I _ ((erase_subset _ _).trans (erase_subset _ _))
            (fun σ k => if (a ij.1 σ k ∧ a ij.1 σ (k + 1)) ∧ (a ij.2 σ k ∧ a ij.2 σ (k + 1))
              then 1 else 0), hJcard _ hi _ hj hne]

/-- Code of a full square of `H` on two directions: an edge of `H` missing from `G`, the other
direction, and an orientation bit. -/
def sqCode (G : Finset (Fin n × Finset (Fin n))) (t : (_ : Fin n × Fin n) × Finset (Fin n)) :
    (Fin n × Finset (Fin n)) × Fin n × Bool :=
  if (t.1.1, t.2) ∉ G then ((t.1.1, t.2), t.1.2, true)
  else if (t.1.2, t.2) ∉ G then ((t.1.2, t.2), t.1.1, false)
  else if (t.1.2, insert t.1.1 t.2) ∉ G then ((t.1.2, insert t.1.1 t.2), t.1.1, false)
  else ((t.1.1, insert t.1.2 t.2), t.1.2, true)

/-- Left inverse of `sqCode`. -/
def sqDecode (c : (Fin n × Finset (Fin n)) × Fin n × Bool) : (_ : Fin n × Fin n) × Finset (Fin n) :=
  if c.2.2 then ⟨(c.1.1, c.2.1), if c.2.1 ∈ c.1.2 then c.1.2.erase c.2.1 else c.1.2⟩
  else ⟨(c.2.1, c.1.1), if c.2.1 ∈ c.1.2 then c.1.2.erase c.2.1 else c.1.2⟩

theorem sqCode_spec {b : ℕ} {blk : Fin n → Fin b} {β : Fin b}
    {H G : Finset (Fin n × Finset (Fin n))} (hsf : SquareFree G) {i j : Fin n} {x : Finset (Fin n)}
    (hi : i ∈ blockOf blk β) (hj : j ∈ blockOf blk β) (hij : i ≠ j) (hix : i ∉ x) (hjx : j ∉ x)
    (hfull : IsFullSquare H i j x) :
    sqCode G ⟨(i, j), x⟩ ∈
        ((H \ G).filter (fun e => blk e.1 = β)) ×ˢ (blockOf blk β ×ˢ (univ : Finset Bool)) ∧
      sqDecode (sqCode G ⟨(i, j), x⟩) = ⟨(i, j), x⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := hfull
  have hbi : blk i = β := (mem_filter.1 hi).2
  have hbj : blk j = β := (mem_filter.1 hj).2
  by_cases g1 : (i, x) ∈ G
  · by_cases g2 : (j, x) ∈ G
    · by_cases g3 : (j, insert i x) ∈ G
      · have g4 : (i, insert j x) ∉ G := fun g4 => hsf i j x hij hix hjx ⟨g1, g2, g3, g4⟩
        have hc : sqCode G ⟨(i, j), x⟩ = ((i, insert j x), j, true) := by
          simp [sqCode, g1, g2, g3]
        rw [hc]
        exact ⟨by simp [h4, g4, hbi, hj], by simp [sqDecode, erase_insert hjx]⟩
      · have hc : sqCode G ⟨(i, j), x⟩ = ((j, insert i x), i, false) := by
          simp [sqCode, g1, g2, g3]
        rw [hc]
        exact ⟨by simp [h3, g3, hbj, hi], by simp [sqDecode, erase_insert hix]⟩
    · have hc : sqCode G ⟨(i, j), x⟩ = ((j, x), i, false) := by
        simp [sqCode, g1, g2]
      rw [hc]
      exact ⟨by simp [h2, g2, hbj, hi], by simp [sqDecode, hix]⟩
  · have hc : sqCode G ⟨(i, j), x⟩ = ((i, x), j, true) := by
      simp [sqCode, g1]
    rw [hc]
    exact ⟨by simp [h1, g1, hbi, hj], by simp [sqDecode, hjx]⟩

/-- Ordered pairs of directions of a block together with a full square of `H` on them number at
most `2 s R_β`. -/
theorem card_fullSquares_le {b : ℕ} (blk : Fin n → Fin b) (β : Fin b)
    (H G : Finset (Fin n × Finset (Fin n))) (hsf : SquareFree G)
    (X : Fin n × Fin n → Finset (Finset (Fin n)))
    (hX : ∀ ij ∈ (blockOf blk β).offDiag, ∀ x ∈ X ij,
      ij.1 ∉ x ∧ ij.2 ∉ x ∧ IsFullSquare H ij.1 ij.2 x) :
    ((blockOf blk β).offDiag.sigma X).card ≤
      ((H \ G).filter (fun e => blk e.1 = β)).card * ((blockOf blk β).card * 2) := by
  calc _ ≤ (((H \ G).filter (fun e => blk e.1 = β)) ×ˢ
        (blockOf blk β ×ˢ (univ : Finset Bool))).card := by
        apply card_le_card_of_injOn (sqCode G)
        · intro t ht
          obtain ⟨hij, hx⟩ := mem_sigma.1 (mem_coe.1 ht)
          obtain ⟨hi, hj, hne⟩ := mem_offDiag.1 hij
          obtain ⟨h1, h2, h3⟩ := hX _ hij _ hx
          exact mem_coe.2 (sqCode_spec hsf hi hj hne h1 h2 h3).1
        · intro t ht t' ht' h
          have key : ∀ t ∈ (blockOf blk β).offDiag.sigma X, sqDecode (sqCode G t) = t := by
            intro t ht
            obtain ⟨hij, hx⟩ := mem_sigma.1 ht
            obtain ⟨hi, hj, hne⟩ := mem_offDiag.1 hij
            obtain ⟨h1, h2, h3⟩ := hX _ hij _ hx
            exact (sqCode_spec hsf hi hj hne h1 h2 h3).2
          calc t = sqDecode (sqCode G t) := (key t (mem_coe.1 ht)).symm
            _ = sqDecode (sqCode G t') := by rw [h]
            _ = t' := key t' (mem_coe.1 ht')
    _ = _ := by simp [card_product]

/-- The edges of block `β` of a description `H`: at most `(s + 1) 2^{n-1} / 2 + √(2^{n-1} s R_β)`
where `s` is the block size and `R_β` the number of block-`β` edges of `H` missing from `G`. -/
theorem block_edges_le {b : ℕ} {blk : Fin n → Fin b} {H G : Finset (Fin n × Finset (Fin n))}
    (hH : IsBlockWeightDescription blk H) (hsf : SquareFree G) (β : Fin b) :
    ((H.filter (fun e => blk e.1 = β)).card : ℝ) ≤
      (((blockOf blk β).card : ℝ) + 1) * 2 ^ (n - 1) / 2 +
        Real.sqrt (2 ^ (n - 1) * (blockOf blk β).card *
          ((H \ G).filter (fun e => blk e.1 = β)).card) := by
  classical
  obtain ⟨hsub, hg⟩ := hH
  choose g hg using hg
  have hdirsum : (H.filter (fun e => blk e.1 = β)).card =
      ∑ i ∈ blockOf blk β, (univ.filter (fun x : Finset (Fin n) => (i, x) ∈ H)).card := by
    rw [card_eq_sum_dir, blockOf, sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · congr 1
      ext x
      simp [h]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x _ hx
      exact h (mem_filter.1 hx).2
  have hm : (0 : ℝ) ≤ 2 ^ (n - 1) := by positivity
  have hsq0 : 0 ≤ Real.sqrt (2 ^ (n - 1) * (blockOf blk β).card *
      ((H \ G).filter (fun e => blk e.1 = β)).card) := Real.sqrt_nonneg _
  rcases Nat.lt_or_ge (blockOf blk β).card 2 with hs | hs
  · -- blocks of size at most one: every direction has at most `2^{n-1}` edges
    have hle : (H.filter (fun e => blk e.1 = β)).card ≤ (blockOf blk β).card * 2 ^ (n - 1) := by
      rw [hdirsum]
      calc _ ≤ ∑ i ∈ blockOf blk β, 2 ^ (n - 1) := by
            apply sum_le_sum
            intro i _
            calc _ ≤ (univ.filter (fun x : Finset (Fin n) => i ∉ x)).card := by
                  apply card_le_card
                  intro x hx
                  simp only [mem_filter, mem_univ, true_and] at hx ⊢
                  exact mem_cubeEdges.1 (hsub hx)
              _ = 2 ^ (n - 1) := card_filter_not_mem i
        _ = (blockOf blk β).card * 2 ^ (n - 1) := by rw [sum_const, smul_eq_mul]
    have hle' : ((H.filter (fun e => blk e.1 = β)).card : ℝ) ≤
        ((blockOf blk β).card : ℝ) * 2 ^ (n - 1) := by exact_mod_cast hle
    have hs1 : ((blockOf blk β).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (blockOf blk β).card ≤ 1)
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) hm]
  · obtain ⟨t, ht⟩ : ∃ t, (blockOf blk β).card = t + 2 := ⟨(blockOf blk β).card - 2, by omega⟩
    have hIn : t + 2 ≤ n := by
      have := card_le_univ (blockOf blk β)
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨Q, hQ1, hQ2⟩ :=
      block_count_le ht (fun i σ k => g i (sliceWeights blk β σ k))
    -- each direction of the block, sliced
    have hdir : ∀ i ∈ blockOf blk β, (univ.filter (fun x : Finset (Fin n) => (i, x) ∈ H)).card =
        ∑ x ∈ (univ.erase i).powerset,
          if g i (sliceWeights blk β (x \ blockOf blk β) (x ∩ blockOf blk β).card) then 1 else 0 := by
      intro i _
      rw [sum_boole, Nat.cast_id]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_powerset]
      constructor
      · intro hx
        have hix : i ∉ x := mem_cubeEdges.1 (hsub hx)
        refine ⟨fun y hy => mem_erase.2 ⟨fun h => hix (h ▸ hy), mem_univ y⟩, ?_⟩
        rw [← blockWeights_eq_slice]
        exact (hg i x hix).1 hx
      · rintro ⟨hx, hgx⟩
        have hix : i ∉ x := fun h => (mem_erase.1 (hx h)).1 rfl
        apply (hg i x hix).2
        rw [blockWeights_eq_slice blk β]
        exact hgx
    -- the ordered pairs with a full square
    have hM : (∑ ij ∈ (blockOf blk β).offDiag,
        ∑ x ∈ ((blockOf blk β)ᶜ ∪ ((blockOf blk β).erase ij.1).erase ij.2).powerset,
          (if (g ij.1 (sliceWeights blk β (x \ blockOf blk β) (x ∩ blockOf blk β).card) ∧
                g ij.1 (sliceWeights blk β (x \ blockOf blk β) ((x ∩ blockOf blk β).card + 1))) ∧
              (g ij.2 (sliceWeights blk β (x \ blockOf blk β) (x ∩ blockOf blk β).card) ∧
                g ij.2 (sliceWeights blk β (x \ blockOf blk β) ((x ∩ blockOf blk β).card + 1)))
            then 1 else 0)) ≤
        ((H \ G).filter (fun e => blk e.1 = β)).card * ((blockOf blk β).card * 2) := by
      refine le_trans (le_of_eq ?_) (card_fullSquares_le blk β H G hsf
        (fun ij => (((blockOf blk β)ᶜ ∪ ((blockOf blk β).erase ij.1).erase ij.2).powerset.filter
          (fun x => (g ij.1 (sliceWeights blk β (x \ blockOf blk β) (x ∩ blockOf blk β).card) ∧
                g ij.1 (sliceWeights blk β (x \ blockOf blk β) ((x ∩ blockOf blk β).card + 1))) ∧
              (g ij.2 (sliceWeights blk β (x \ blockOf blk β) (x ∩ blockOf blk β).card) ∧
                g ij.2 (sliceWeights blk β (x \ blockOf blk β) ((x ∩ blockOf blk β).card + 1))))))
        ?_)
      · rw [card_sigma]
        refine sum_congr rfl (fun ij _ => ?_)
        rw [sum_boole, Nat.cast_id]
      · rintro ⟨i, j⟩ hij x hx
        obtain ⟨hi, hj, hne⟩ := mem_offDiag.1 hij
        obtain ⟨hxs', hcond⟩ := mem_filter.1 hx
        have hxs := mem_powerset.1 hxs'
        obtain ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩ := hcond
        have hnot : ∀ l ∈ blockOf blk β, l = i ∨ l = j → l ∉ x := by
          intro l hl hlij hlx
          rcases mem_union.1 (hxs hlx) with h | h
          · exact (mem_compl.1 h) hl
          · rcases hlij with rfl | rfl
            · exact (mem_erase.1 (mem_of_mem_erase h)).1 rfl
            · exact (mem_erase.1 h).1 rfl
        have hix : i ∉ x := hnot i hi (Or.inl rfl)
        have hjx : j ∉ x := hnot j hj (Or.inr rfl)
        have hins : ∀ l ∈ blockOf blk β, l ∉ x →
            blockWeights blk (insert l x) =
              sliceWeights blk β (x \ blockOf blk β) ((x ∩ blockOf blk β).card + 1) := by
          intro l hl hlx
          rw [blockWeights_eq_slice blk β, insert_sdiff_of_mem _ hl, insert_inter_of_mem hl,
            card_insert_of_notMem (fun h => hlx (mem_inter.1 h).1)]
        refine ⟨hix, hjx, ?_, ?_, ?_, ?_⟩
        · exact (hg i x hix).2 (by rw [blockWeights_eq_slice blk β]; exact hi1)
        · exact (hg j x hjx).2 (by rw [blockWeights_eq_slice blk β]; exact hj1)
        · have hj' : j ∉ insert i x := by simp [Ne.symm hne, hjx]
          exact (hg j _ hj').2 (by rw [hins i hi hix]; exact hj2)
        · have hi' : i ∉ insert j x := by simp [hne, hix]
          exact (hg i _ hi').2 (by rw [hins j hj hjx]; exact hi2)
    have hQ : Q ^ 2 ≤ 2 ^ (n - 1) * (blockOf blk β).card *
        ((H \ G).filter (fun e => blk e.1 = β)).card := by
      calc Q ^ 2 ≤ 2 ^ (n - 2) * (((H \ G).filter (fun e => blk e.1 = β)).card *
            ((blockOf blk β).card * 2)) := hQ2.trans (Nat.mul_le_mul_left _ hM)
        _ = 2 ^ (n - 2) * 2 * (blockOf blk β).card *
            ((H \ G).filter (fun e => blk e.1 = β)).card := by ring
        _ = 2 ^ (n - 1) * (blockOf blk β).card *
            ((H \ G).filter (fun e => blk e.1 = β)).card := by
          rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
    have hQr : (Q : ℝ) ≤ Real.sqrt (2 ^ (n - 1) * (blockOf blk β).card *
        ((H \ G).filter (fun e => blk e.1 = β)).card) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast hQ
    have hcount : (H.filter (fun e => blk e.1 = β)).card ≤ (t + 3) * 2 ^ (n - 2) + Q := by
      rw [hdirsum, sum_congr rfl hdir]
      exact hQ1
    have hpow : (2 : ℝ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    have hcount' : ((H.filter (fun e => blk e.1 = β)).card : ℝ) ≤
        ((t : ℝ) + 3) * 2 ^ (n - 2) + Q := by exact_mod_cast hcount
    have hfirst : ((t : ℝ) + 3) * 2 ^ (n - 2) =
        (((blockOf blk β).card : ℝ) + 1) * 2 ^ (n - 1) / 2 := by
      rw [ht, hpow]
      push_cast
      ring
    linarith [hcount', hQr, hfirst]

end Slicing

/-- **WEIGHT-BLOCKS.md, Theorem**: for a block Hamming-weight description `H` with `b` blocks and any
square-free `G ⊆ Q_n`, `ρ(H) ≤ 1/2 + b/(2n) + √δ` where `δ = |E(H) \ E(G)| / (n 2^{n-1})`. -/
theorem weightBlocks_density : WeightBlocks_density := by
  intro n b blk H G hn _ hH _ hsf
  classical
  have hD : (0 : ℝ) < (n : ℝ) * 2 ^ (n - 1) := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hH' : (H.card : ℝ) = ∑ β : Fin b, ((H.filter (fun e => blk e.1 = β)).card : ℝ) := by
    have := card_eq_sum_card_fiberwise (f := fun e : Fin n × Finset (Fin n) => blk e.1) (s := H)
      (t := univ) (fun e _ => mem_coe.2 (mem_univ _))
    exact_mod_cast this
  have hR' : ((H \ G).card : ℝ) =
      ∑ β : Fin b, (((H \ G).filter (fun e => blk e.1 = β)).card : ℝ) := by
    have := card_eq_sum_card_fiberwise (f := fun e : Fin n × Finset (Fin n) => blk e.1)
      (s := H \ G) (t := univ) (fun e _ => mem_coe.2 (mem_univ _))
    exact_mod_cast this
  have hn' : (n : ℝ) = ∑ β : Fin b, ((blockOf blk β).card : ℝ) := by
    have := card_eq_sum_card_fiberwise (f := blk) (s := (univ : Finset (Fin n))) (t := univ)
      (fun e _ => mem_coe.2 (mem_univ _))
    rw [card_univ, Fintype.card_fin] at this
    simp only [blockOf]
    exact_mod_cast this
  have hsum : (H.card : ℝ) ≤ ∑ β : Fin b, ((((blockOf blk β).card : ℝ) + 1) * 2 ^ (n - 1) / 2 +
      Real.sqrt (2 ^ (n - 1) * (blockOf blk β).card *
        ((H \ G).filter (fun e => blk e.1 = β)).card)) := by
    rw [hH']
    exact sum_le_sum (fun β _ => block_edges_le hH hsf β)
  rw [sum_add_distrib] at hsum
  have h1 : ∑ β : Fin b, (((blockOf blk β).card : ℝ) + 1) * 2 ^ (n - 1) / 2 =
      ((n : ℝ) + b) * 2 ^ (n - 1) / 2 := by
    rw [← sum_div, ← sum_mul, sum_add_distrib, ← hn']
    simp
  have h2 : ∑ β : Fin b, Real.sqrt (2 ^ (n - 1) * (blockOf blk β).card *
      ((H \ G).filter (fun e => blk e.1 = β)).card) ≤
      Real.sqrt ((n : ℝ) * 2 ^ (n - 1) * (H \ G).card) := by
    calc _ = ∑ β : Fin b, Real.sqrt (2 ^ (n - 1) * (blockOf blk β).card) *
          Real.sqrt (((H \ G).filter (fun e => blk e.1 = β)).card) :=
          sum_congr rfl (fun β _ => Real.sqrt_mul (by positivity) _)
      _ ≤ Real.sqrt (∑ β : Fin b, 2 ^ (n - 1) * ((blockOf blk β).card : ℝ)) *
          Real.sqrt (∑ β : Fin b, (((H \ G).filter (fun e => blk e.1 = β)).card : ℝ)) :=
          Real.sum_sqrt_mul_sqrt_le _ (fun β => by positivity) (fun β => by positivity)
      _ = Real.sqrt ((n : ℝ) * 2 ^ (n - 1) * (H \ G).card) := by
          rw [← mul_sum, ← hn', ← hR', ← Real.sqrt_mul (by positivity)]
          congr 1
          ring
  have hsqrt : (n : ℝ) * 2 ^ (n - 1) * Real.sqrt (deletionFraction H G) =
      Real.sqrt ((n : ℝ) * 2 ^ (n - 1) * (H \ G).card) := by
    have : (n : ℝ) * 2 ^ (n - 1) * (H \ G).card =
        ((n : ℝ) * 2 ^ (n - 1)) ^ 2 * deletionFraction H G := by
      unfold deletionFraction
      field_simp
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD.le]
  unfold density
  rw [div_le_iff₀ hD]
  have e : (1 / 2 + (b : ℝ) / (2 * n) + Real.sqrt (deletionFraction H G)) * ((n : ℝ) * 2 ^ (n - 1)) =
      ((n : ℝ) + b) * 2 ^ (n - 1) / 2 + (n : ℝ) * 2 ^ (n - 1) * Real.sqrt (deletionFraction H G) := by
    field_simp
  rw [e, hsqrt]
  linarith

/-- Per-graph form of the approximate statement: a square-free `G` within edit fraction
`e = |E(G) Δ E(H)| / (n 2^{n-1})` of a block Hamming-weight description `H` with `b` blocks has
`ρ(G) ≤ 1/2 + (b/n)/2 + √e + e`. -/
theorem density_le_blockWeight_edit {n b : ℕ} {blk : Fin n → Fin b}
    {H G : Finset (Fin n × Finset (Fin n))} (hsurj : Function.Surjective blk)
    (hH : IsBlockWeightDescription blk H) (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    density G ≤ 1 / 2 + (b : ℝ) / n / 2 +
      Real.sqrt ((((G \ H) ∪ (H \ G)).card : ℝ) / ((n : ℝ) * 2 ^ (n - 1))) +
      (((G \ H) ∪ (H \ G)).card : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : density G = 0 := by simp [density]
    rw [h0]
    positivity
  have hD : (0 : ℝ) < (n : ℝ) * 2 ^ (n - 1) := by positivity
  have hHd := weightBlocks_density n b blk H G hn hsurj hH hG hsf
  have hcard : (G.card : ℝ) ≤ H.card + (G \ H).card := by
    have := card_le_card_sdiff_add_card (s := G) (t := H)
    exact_mod_cast (by omega : G.card ≤ H.card + (G \ H).card)
  have hGH : ((G \ H).card : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) ≤
      (((G \ H) ∪ (H \ G)).card : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card subset_union_left) hD.le
  have hdel : deletionFraction H G ≤
      (((G \ H) ∪ (H \ G)).card : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card subset_union_right) hD.le
  have hsq := Real.sqrt_le_sqrt hdel
  have hdens : density G ≤ density H + ((G \ H).card : ℝ) / ((n : ℝ) * 2 ^ (n - 1)) := by
    unfold density
    rw [← add_div]
    exact div_le_div_of_nonneg_right hcard hD.le
  have hb : (b : ℝ) / (2 * n) = (b : ℝ) / n / 2 := by ring
  linarith

/-- **WEIGHT-BLOCKS.md, "In particular"**: square-free graphs with a vanishing fraction of blocks
and a vanishing edit distance to a block Hamming-weight description have `limsup` density at most
`1/2`. -/
theorem weightBlocks_approximate : WeightBlocks_approximate := by
  intro dim b blk H G hb hall hedit ε hε
  have h1 := (tendsto_order.1 hb).2 (ε / 2) (div_pos hε (by norm_num))
  have h2 := (tendsto_order.1 hedit).2 (ε / 4) (div_pos hε (by norm_num))
  have h3 := (tendsto_order.1 hedit).2 ((ε / 4) ^ 2) (pow_pos (div_pos hε (by norm_num)) 2)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  obtain ⟨hsurj, hH, hG, hsf⟩ := hall t
  have key := density_le_blockWeight_edit hsurj hH hG hsf
  have hsq : Real.sqrt ((((G t \ H t) ∪ (H t \ G t)).card : ℝ) /
      ((dim t : ℝ) * 2 ^ (dim t - 1))) < ε / 4 := by
    rw [← Real.sqrt_sq (div_pos hε (by norm_num : (0 : ℝ) < 4)).le]
    exact Real.sqrt_lt_sqrt (by positivity) ht3
  linarith

end MathProofs.Erdos86.Barriers
