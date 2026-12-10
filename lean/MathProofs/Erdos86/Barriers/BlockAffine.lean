import MathProofs.Erdos86.Barriers.CompleteBlocks

/-!
# Block-affine seeds

The counting steps of PROOF.md Theorem 4. Let `blk : Fin n → Fin B` be a surjective block map, `T`
a tournament on the blocks and `a = blockAffineMatrix blk T`: `a_{ij} = 1` for distinct `i, j` in
a common block, and `a_{ij} = T(blk i, blk j)` across blocks. Write `m = 2^{n-1}`, `d_β` for the
out-degree of the block `β` in `T` and `b_β` for its size.

* Every block is complete for `a` (`isCompleteOn_block`), so `CompleteBlocks` applies inside each
  block.
* Representatives (`repBlockers`): fix a direction `rep γ` in each block `γ`. The representatives
  of the out-neighbour blocks of `blk i` form a blocker system (`isBlockerSystem_repBlockers`)
  with `|C i| = d_{blk i}`, on which the matrix induces a tournament
  (`inducesTournament_repBlockers`).
* At most one direction has an all-zero row (`card_zeroRows_le_one`): it would be a singleton sink
  block.
* No deletions (`card_added_le_of_subset`): the additions in block `β` number at most
  `m / 2^{⌊d_β/2⌋} ≤ 2 m (3/4)^{d_β}` (`CompleteBlocks.card_addedIn_mul_le_of_subset`), and the
  Kraft-type inequality `Σ_β 3^{d_β} 4^{B−1−d_β} ≤ 4^B` of `TournamentCounting` sums these to at
  most `8 m`. This replaces PROOF.md's sorted-outdegree geometric series.
* Large blocks, `b_β > K` (`exists_card_large_le`): by the layer argument in each block,
  `(A_β − m)² ≤ m b_β R_β`; Cauchy–Schwarz over the large blocks bounds their additions by
  `L m + U` with `U² ≤ n m R`, where `L ≤ n/K` counts the large blocks
  (`card_largeBlocks_mul_le`).
* Small blocks, `b_β ≤ K`: their easy additions number at most `16 K 2^n = 32 K m`
  (`card_smallEasy_le`), and their hard additions `H` satisfy `|H|² ≤ K m · 32 (n − 1) R`
  (`card_smallHard_sq_le`), by the quadratic mass bound of `TournamentCounting` on `T` with
  per-block masses at most `K m`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace BlockAffine

open TournamentCounting BlockingSquares CompleteBlocks

variable {n B : ℕ} {blk : Fin n → Fin B} {T : Fin B → Fin B → ZMod 2}

/-! ### The coefficient matrix -/

theorem blockAffineMatrix_self (i : Fin n) : blockAffineMatrix blk T i i = 0 := by
  simp [blockAffineMatrix]

theorem blockAffineMatrix_of_blk_eq {i j : Fin n} (hij : i ≠ j) (h : blk i = blk j) :
    blockAffineMatrix blk T i j = 1 := by
  simp [blockAffineMatrix, hij, h]

theorem blockAffineMatrix_of_blk_ne {i j : Fin n} (h : blk i ≠ blk j) :
    blockAffineMatrix blk T i j = T (blk i) (blk j) := by
  have hij : i ≠ j := fun hij => h (by rw [hij])
  simp [blockAffineMatrix, hij, h]

/-- At most one direction has no `j` with `a_{ij} = 1`. -/
theorem card_zeroRows_le_one (hT : IsTournament T) :
    (univ.filter fun i => outNbrs (blockAffineMatrix blk T) i = ∅).card ≤ 1 := by
  rw [card_le_one]
  intro i hi i' hi'
  rw [mem_filter] at hi hi'
  by_contra hne
  have h1 : ∀ j, blockAffineMatrix blk T i j ≠ 1 := fun j h =>
    eq_empty_iff_forall_notMem.1 hi.2 j (mem_outNbrs.2 h)
  have h2 : ∀ j, blockAffineMatrix blk T i' j ≠ 1 := fun j h =>
    eq_empty_iff_forall_notMem.1 hi'.2 j (mem_outNbrs.2 h)
  by_cases hb : blk i = blk i'
  · exact h1 i' (blockAffineMatrix_of_blk_eq hne hb)
  · rcases eq_one_or_eq_one hT hb with h | h
    · exact h1 i' (by rw [blockAffineMatrix_of_blk_ne hb]; exact h)
    · exact h2 i (by rw [blockAffineMatrix_of_blk_ne (Ne.symm hb)]; exact h)

/-! ### Blocks -/

/-- The directions of the block `β`. -/
def block (blk : Fin n → Fin B) (β : Fin B) : Finset (Fin n) :=
  univ.filter fun i => blk i = β

@[simp] theorem mem_block {i : Fin n} {β : Fin B} : i ∈ block blk β ↔ blk i = β := by
  simp [block]

theorem isCompleteOn_block (β : Fin B) :
    IsCompleteOn (blockAffineMatrix blk T) (block blk β) := fun _ hi _ hj hij =>
  blockAffineMatrix_of_blk_eq hij ((mem_block.1 hi).trans (mem_block.1 hj).symm)

theorem sum_card_block : ∑ β, (block blk β).card = n := by
  have h := card_eq_sum_card_fiberwise (f := blk) (s := (univ : Finset (Fin n))) (t := univ)
    fun i _ => mem_coe.2 (mem_univ _)
  rw [card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Splitting a set of edges by the block of their direction. -/
theorem sum_card_filter_block (E : Finset (Fin n × Finset (Fin n))) :
    ∑ β, (E.filter fun d => d.1 ∈ block blk β).card = E.card := by
  rw [card_eq_sum_card_fiberwise (f := fun d : Fin n × Finset (Fin n) => blk d.1) (t := univ)
    fun d _ => mem_coe.2 (mem_univ _)]
  refine sum_congr rfl fun β _ => ?_
  congr 1
  exact filter_congr fun d _ => mem_block

/-- Regrouping a sum over directions by blocks. -/
theorem sum_comp_blk (g : Fin B → ℕ) : ∑ i, g (blk i) = ∑ β, (block blk β).card * g β := by
  rw [← sum_fiberwise_of_maps_to (g := blk) (t := univ) fun i _ => mem_univ _]
  refine sum_congr rfl fun β _ => ?_
  calc ∑ i ∈ univ.filter (fun i => blk i = β), g (blk i)
      = ∑ i ∈ block blk β, g β := sum_congr rfl fun i hi => by rw [mem_block.1 hi]
    _ = (block blk β).card * g β := by rw [sum_const, smul_eq_mul]

/-- A set of cube edges has at most `b_β 2^{n-1}` edges in the directions of the block `β`. -/
theorem card_filter_blk_le {E : Finset (Fin n × Finset (Fin n))} (hE : E ⊆ cubeEdges n)
    (β : Fin B) : (E.filter fun e => blk e.1 = β).card ≤ (block blk β).card * 2 ^ (n - 1) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := block blk β)
    fun e he => mem_coe.2 (mem_block.2 (mem_filter.1 he).2)]
  calc ∑ i ∈ block blk β, ((E.filter fun e => blk e.1 = β).filter fun e => e.1 = i).card
      ≤ ∑ _i ∈ block blk β, 2 ^ (n - 1) :=
        sum_le_sum fun i _ => card_filter_fst_eq_le ((filter_subset _ _).trans hE) i
    _ = (block blk β).card * 2 ^ (n - 1) := by rw [sum_const, smul_eq_mul]

/-! ### Representatives of the out-neighbour blocks -/

/-- One representative direction of each out-neighbour block of the block of `i`. -/
def repBlockers (blk : Fin n → Fin B) (T : Fin B → Fin B → ZMod 2) (rep : Fin B → Fin n)
    (i : Fin n) : Finset (Fin n) :=
  (outNbrs T (blk i)).image rep

variable {rep : Fin B → Fin n}

theorem card_repBlockers (hrep : ∀ β, blk (rep β) = β) (i : Fin n) :
    (repBlockers blk T rep i).card = (outNbrs T (blk i)).card :=
  card_image_of_injective _ (Function.LeftInverse.injective hrep)

theorem isBlockerSystem_repBlockers (hT : IsTournament T) (hrep : ∀ β, blk (rep β) = β) :
    IsBlockerSystem (blockAffineMatrix blk T) (repBlockers blk T rep) where
  diag := blockAffineMatrix_self
  out i j hj := by
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hj
    have hT1 : T (blk i) γ = 1 := mem_outNbrs.1 hγ
    have hne : blk i ≠ blk (rep γ) := by
      rw [hrep]
      exact ne_of_eq_one hT hT1
    rw [blockAffineMatrix_of_blk_ne hne, hrep]
    exact hT1
  back i j hj := by
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hj
    have hT1 : T (blk i) γ = 1 := mem_outNbrs.1 hγ
    have hne : blk (rep γ) ≠ blk i := by
      rw [hrep]
      exact (ne_of_eq_one hT hT1).symm
    rw [blockAffineMatrix_of_blk_ne hne, hrep]
    exact eq_zero_of_eq_one hT hT1

/-- Representatives of distinct blocks are joined as their blocks are in `T`, so the matrix
induces a tournament on every set of representatives. -/
theorem inducesTournament_repBlockers (hT : IsTournament T) (hrep : ∀ β, blk (rep β) = β)
    (i : Fin n) : InducesTournament (blockAffineMatrix blk T) (repBlockers blk T rep i) := by
  intro j hj k hk hjk
  obtain ⟨γ, -, rfl⟩ := mem_image.1 hj
  obtain ⟨γ', -, rfl⟩ := mem_image.1 hk
  have hne : γ ≠ γ' := fun h => hjk (by rw [h])
  have h1 : blk (rep γ) ≠ blk (rep γ') := by
    rw [hrep, hrep]
    exact hne
  rw [blockAffineMatrix_of_blk_ne h1, blockAffineMatrix_of_blk_ne h1.symm, hrep, hrep]
  exact hT.2 γ γ' hne

/-! ### No deletions -/

/-- `4^d ≤ 2 · 3^d · 2^{⌊d/2⌋}`. -/
theorem pow_four_le (d : ℕ) : 4 ^ d ≤ 2 * 3 ^ d * 2 ^ (d / 2) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.lt_or_ge d 2 with hd | hd
    · interval_cases d <;> norm_num
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      have h := ih e (by omega)
      have h2 : (e + 2) / 2 = e / 2 + 1 := by omega
      rw [h2]
      calc 4 ^ (e + 2) = 4 ^ e * 16 := by ring
        _ ≤ (2 * 3 ^ e * 2 ^ (e / 2)) * 18 := Nat.mul_le_mul h (by norm_num)
        _ = 2 * 3 ^ (e + 2) * 2 ^ (e / 2 + 1) := by ring

/-- **No deletions.** If `S ⊆ G`, there are at most `4 · 2^n` additions. -/
theorem card_added_le_of_subset (hn : 0 < n) (hsurj : Function.Surjective blk)
    (hT : IsTournament T) {b : Fin n → ZMod 2} {G : Finset (Fin n × Finset (Fin n))}
    (hSG : affineSeed (blockAffineMatrix blk T) b ⊆ G) (hG : G ⊆ cubeEdges n)
    (hsf : SquareFree G) :
    (G \ affineSeed (blockAffineMatrix blk T) b).card ≤ 4 * 2 ^ n := by
  have hrep : ∀ β, blk (Function.surjInv hsurj β) = β := Function.surjInv_eq hsurj
  have hC := isBlockerSystem_repBlockers hT hrep
  have hB : 0 < B := Fin.pos (blk ⟨0, hn⟩)
  have hblock : ∀ β, (addedIn (blockAffineMatrix blk T) b (block blk β) G).card * 4 ^ (B - 1) ≤
      2 ^ n * (3 ^ (outNbrs T β).card * 4 ^ (B - 1 - (outNbrs T β).card)) := by
    intro β
    have hCD : ∀ i ∈ block blk β, repBlockers blk T (Function.surjInv hsurj) i =
        repBlockers blk T (Function.surjInv hsurj) (Function.surjInv hsurj β) := by
      intro i hi
      rw [repBlockers, repBlockers, mem_block.1 hi, hrep]
    have h1 := card_addedIn_mul_le_of_subset hn hC (inducesTournament_repBlockers hT hrep _)
      (isCompleteOn_block β) hSG hG hsf hCD
    rw [card_repBlockers hrep, hrep] at h1
    set A := (addedIn (blockAffineMatrix blk T) b (block blk β) G).card
    set d := (outNbrs T β).card
    have hdB : d ≤ B - 1 := card_outNbrs_le hT β
    have h2n : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h3 : A * 4 ^ d ≤ 2 ^ n * 3 ^ d := by
      calc A * 4 ^ d ≤ A * (2 * 3 ^ d * 2 ^ (d / 2)) := Nat.mul_le_mul_left _ (pow_four_le d)
        _ = 2 * 3 ^ d * (A * 2 ^ (d / 2)) := by ring
        _ ≤ 2 * 3 ^ d * 2 ^ (n - 1) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ n * 3 ^ d := by rw [h2n]; ring
    calc A * 4 ^ (B - 1) = A * 4 ^ d * 4 ^ (B - 1 - d) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hdB]
      _ ≤ 2 ^ n * 3 ^ d * 4 ^ (B - 1 - d) := Nat.mul_le_mul_right _ h3
      _ = 2 ^ n * (3 ^ d * 4 ^ (B - 1 - d)) := by ring
  have hkraft : ∑ β, 3 ^ (outNbrs T β).card * 4 ^ (B - 1 - (outNbrs T β).card) ≤ 4 ^ B :=
    sum_pow_mul_pow_le hT 3
  have h4 : (4 : ℕ) ^ B = 4 * 4 ^ (B - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : (G \ affineSeed (blockAffineMatrix blk T) b).card * 4 ^ (B - 1) ≤
      4 * 2 ^ n * 4 ^ (B - 1) := by
    rw [← sum_card_filter_block (blk := blk), sum_mul]
    calc ∑ β, ((G \ affineSeed (blockAffineMatrix blk T) b).filter
            fun d => d.1 ∈ block blk β).card * 4 ^ (B - 1)
        ≤ ∑ β, 2 ^ n * (3 ^ (outNbrs T β).card * 4 ^ (B - 1 - (outNbrs T β).card)) :=
          sum_le_sum fun β _ => hblock β
      _ = 2 ^ n * ∑ β, 3 ^ (outNbrs T β).card * 4 ^ (B - 1 - (outNbrs T β).card) := by
          rw [mul_sum]
      _ ≤ 2 ^ n * 4 ^ B := Nat.mul_le_mul_left _ hkraft
      _ = 4 * 2 ^ n * 4 ^ (B - 1) := by rw [h4]; ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-! ### Large blocks -/

/-- The blocks of more than `K` directions. -/
def largeBlocks (blk : Fin n → Fin B) (K : ℕ) : Finset (Fin B) :=
  univ.filter fun β => K < (block blk β).card

theorem notMem_largeBlocks {K : ℕ} {β : Fin B} :
    β ∉ largeBlocks blk K ↔ (block blk β).card ≤ K := by
  simp [largeBlocks]

/-- There are at most `n / K` large blocks. -/
theorem card_largeBlocks_mul_le (K : ℕ) : (largeBlocks blk K).card * K ≤ n := by
  calc (largeBlocks blk K).card * K ≤ ∑ β ∈ largeBlocks blk K, (block blk β).card := by
        rw [card_eq_sum_ones, sum_mul]
        refine sum_le_sum fun β hβ => ?_
        have := (mem_filter.1 hβ).2
        omega
    _ ≤ ∑ β, (block blk β).card := sum_le_sum_of_subset (subset_univ _)
    _ = n := sum_card_block

/-- From `A² ≤ m (c + A)`: `(A − m)² ≤ m c`. -/
theorem tsub_sq_le {A m c : ℕ} (h : A ^ 2 ≤ m * (c + A)) : (A - m) ^ 2 ≤ m * c := by
  rcases le_or_gt A m with hA | hA
  · rw [Nat.sub_eq_zero_of_le hA]
    simp
  · obtain ⟨u, rfl⟩ : ∃ u, A = m + u := ⟨A - m, by omega⟩
    rw [Nat.add_sub_cancel_left]
    nlinarith

variable {a : Fin n → Fin n → ZMod 2}

/-- **Large blocks.** If every block is complete for `a`, the additions in the large blocks
number at most `L m + U` with `U² ≤ n m R`, where `L` is the number of large blocks. -/
theorem exists_card_large_le (hn : 0 < n) (hD : ∀ β, IsCompleteOn a (block blk β)) (K : ℕ)
    {b : Fin n → ZMod 2} {G : Finset (Fin n × Finset (Fin n))} (hG : G ⊆ cubeEdges n)
    (hsf : SquareFree G) :
    ∃ U : ℕ, ((G \ affineSeed a b).filter fun e => blk e.1 ∈ largeBlocks blk K).card ≤
        (largeBlocks blk K).card * 2 ^ (n - 1) + U ∧
      U ^ 2 ≤ n * (2 ^ (n - 1) * (affineSeed a b \ G).card) := by
  set L := largeBlocks blk K with hL
  set A : Fin B → ℕ := fun β => (addedIn a b (block blk β) G).card with hA
  set Rb : Fin B → ℕ := fun β => ((affineSeed a b \ G).filter fun d => d.1 ∈ block blk β).card
    with hRb
  refine ⟨∑ β ∈ L, (A β - 2 ^ (n - 1)), ?_, ?_⟩
  · have hsplit : ((G \ affineSeed a b).filter fun e => blk e.1 ∈ L).card = ∑ β ∈ L, A β := by
      rw [card_eq_sum_card_fiberwise (f := fun e : Fin n × Finset (Fin n) => blk e.1) (t := L)
        fun e he => mem_coe.2 (mem_filter.1 he).2]
      refine sum_congr rfl fun β hβ => ?_
      simp only [hA, addedIn, filter_filter]
      congr 1
      refine filter_congr fun e _ => ?_
      rw [mem_block]
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        exact ⟨h ▸ hβ, h⟩
    rw [hsplit]
    calc ∑ β ∈ L, A β ≤ ∑ β ∈ L, (2 ^ (n - 1) + (A β - 2 ^ (n - 1))) :=
          sum_le_sum fun β _ => le_add_tsub
      _ = L.card * 2 ^ (n - 1) + ∑ β ∈ L, (A β - 2 ^ (n - 1)) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
  · have hu : ∀ β ∈ L, (A β - 2 ^ (n - 1)) ^ 2 ≤ (block blk β).card * (2 ^ (n - 1) * Rb β) := by
      intro β _
      have h := tsub_sq_le (card_addedIn_sq_le (b := b) hn (hD β) hG hsf)
      calc (A β - 2 ^ (n - 1)) ^ 2 ≤ 2 ^ (n - 1) * ((block blk β).card * Rb β) := h
        _ = (block blk β).card * (2 ^ (n - 1) * Rb β) := by ring
    have hCS := sum_sq_le_sum_mul_sum_of_sq_le_mul L (fun _ _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) hu
    calc (∑ β ∈ L, (A β - 2 ^ (n - 1))) ^ 2
        ≤ (∑ β ∈ L, (block blk β).card) * ∑ β ∈ L, 2 ^ (n - 1) * Rb β := hCS
      _ = (∑ β ∈ L, (block blk β).card) * (2 ^ (n - 1) * ∑ β ∈ L, Rb β) := by
          rw [← mul_sum]
      _ ≤ n * (2 ^ (n - 1) * (affineSeed a b \ G).card) := by
          refine Nat.mul_le_mul ?_ (Nat.mul_le_mul_left _ ?_)
          · exact (sum_le_sum_of_subset (subset_univ L)).trans sum_card_block.le
          · exact (sum_le_sum_of_subset (subset_univ L)).trans (sum_card_filter_block _).le

/-! ### Small blocks -/

variable {C : Fin n → Finset (Fin n)}

/-- **Easy additions in small blocks.** At most `16 K 2^n` edges in directions of blocks of at
most `K` directions are easy. -/
theorem card_smallEasy_le (hn : 0 < n) (hT : IsTournament T) (hC : IsBlockerSystem a C)
    (hCT : ∀ i, InducesTournament a (C i)) (hCcard : ∀ i, (C i).card = (outNbrs T (blk i)).card)
    (K : ℕ) (b : Fin n → ZMod 2) :
    ((cubeEdges n).filter fun e => blk e.1 ∉ largeBlocks blk K ∧ IsEasy a b C e).card ≤
      16 * K * 2 ^ n := by
  have hB : 0 < B := Fin.pos (blk ⟨0, hn⟩)
  set E := (cubeEdges n).filter fun e => blk e.1 ∉ largeBlocks blk K ∧ IsEasy a b C e with hE
  set F : Fin B → ℕ := fun β => 15 ^ (outNbrs T β).card * 16 ^ (B - 1 - (outNbrs T β).card)
    with hF
  have hdir : ∀ i, (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E).card * 16 ^ (B - 1) ≤
      2 ^ n * (if blk i ∈ largeBlocks blk K then 0 else F (blk i)) := by
    intro i
    by_cases hi : blk i ∈ largeBlocks blk K
    · have h0 : (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E) = ∅ :=
        filter_eq_empty_iff.2 fun x _ hx => (mem_filter.1 hx).2.1 hi
      rw [h0, card_empty, zero_mul]
      exact Nat.zero_le _
    · rw [ite_eq_right hi]
      have hsub : (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E) ⊆
          univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b C (i, x) := by
        intro x hx
        simp only [hE, mem_filter, mem_univ, true_and, mem_cubeEdges] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
      have h1 := card_easy_dir_mul_le hC b i (hCT i)
      rw [hCcard i] at h1
      have hd := card_outNbrs_le hT (blk i)
      set c := (univ.filter fun x : Finset (Fin n) => i ∉ x ∧ IsEasy a b C (i, x)).card
      set d := (outNbrs T (blk i)).card
      calc (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E).card * 16 ^ (B - 1)
          ≤ c * 16 ^ (B - 1) := Nat.mul_le_mul_right _ (card_le_card hsub)
        _ = c * 16 ^ d * 16 ^ (B - 1 - d) := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hd]
        _ ≤ 15 ^ d * 2 ^ n * 16 ^ (B - 1 - d) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ n * F (blk i) := by
            simp only [hF]
            ring
  have hgroup : ∑ i : Fin n, (if blk i ∈ largeBlocks blk K then 0 else F (blk i)) =
      ∑ β, (block blk β).card * (if β ∈ largeBlocks blk K then 0 else F β) :=
    sum_comp_blk (fun β => if β ∈ largeBlocks blk K then 0 else F β)
  have hsmall : ∀ β, (block blk β).card * (if β ∈ largeBlocks blk K then 0 else F β) ≤
      K * F β := by
    intro β
    by_cases hβ : β ∈ largeBlocks blk K
    · rw [ite_eq_left hβ, mul_zero]
      exact Nat.zero_le _
    · rw [ite_eq_right hβ]
      exact Nat.mul_le_mul_right _ (notMem_largeBlocks.1 hβ)
  have hkraft : ∑ β, F β ≤ 16 ^ B := sum_pow_mul_pow_le hT 15
  have h16 : (16 : ℕ) ^ B = 16 * 16 ^ (B - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : E.card * 16 ^ (B - 1) ≤ 16 * K * 2 ^ n * 16 ^ (B - 1) := by
    rw [card_eq_sum_dir, sum_mul]
    calc ∑ i, (univ.filter fun x : Finset (Fin n) => (i, x) ∈ E).card * 16 ^ (B - 1)
        ≤ ∑ i, 2 ^ n * (if blk i ∈ largeBlocks blk K then 0 else F (blk i)) :=
          sum_le_sum fun i _ => hdir i
      _ = 2 ^ n * ∑ β, (block blk β).card * (if β ∈ largeBlocks blk K then 0 else F β) := by
          rw [← mul_sum, hgroup]
      _ ≤ 2 ^ n * ∑ β, K * F β := Nat.mul_le_mul_left _ (sum_le_sum fun β _ => hsmall β)
      _ = 2 ^ n * (K * ∑ β, F β) := by rw [← mul_sum]
      _ ≤ 2 ^ n * (K * 16 ^ B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkraft)
      _ = 16 * K * 2 ^ n * 16 ^ (B - 1) := by rw [h16]; ring
  exact Nat.le_of_mul_le_mul_right key (by positivity)

/-- **Hard additions in small blocks.** The added edges in blocks of at most `K` directions that
are not easy satisfy `|H|² ≤ K 2^{n-1} · 32 (n − 1) R`. -/
theorem card_smallHard_sq_le (hT : IsTournament T) (hC : IsBlockerSystem a C)
    (hCcard : ∀ i, (C i).card = (outNbrs T (blk i)).card) (K : ℕ) {b : Fin n → ZMod 2}
    {G : Finset (Fin n × Finset (Fin n))} (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) :
    ((G \ affineSeed a b).filter fun e =>
        blk e.1 ∉ largeBlocks blk K ∧ ¬ IsEasy a b C e).card ^ 2 ≤
      K * 2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card)) := by
  set H := (G \ affineSeed a b).filter fun e => blk e.1 ∉ largeBlocks blk K ∧ ¬ IsEasy a b C e
    with hH
  set A : Fin B → ℕ := fun β => (H.filter fun e => blk e.1 = β).card with hA
  have hHG : H ⊆ cubeEdges n := (filter_subset _ _).trans (sdiff_subset.trans hG)
  have hAle : ∀ β, A β ≤ K * 2 ^ (n - 1) := by
    intro β
    by_cases hβ : β ∈ largeBlocks blk K
    · have h0 : H.filter (fun e => blk e.1 = β) = ∅ :=
        filter_eq_empty_iff.2 fun e he hb => (mem_filter.1 he).2.1 (hb ▸ hβ)
      simp only [hA, h0, card_empty]
      exact Nat.zero_le _
    · calc A β ≤ (block blk β).card * 2 ^ (n - 1) := card_filter_blk_le hHG β
        _ ≤ K * 2 ^ (n - 1) := Nat.mul_le_mul_right _ (notMem_largeBlocks.1 hβ)
  have hHsum : H.card = ∑ β, A β :=
    card_eq_sum_card_fiberwise (f := fun e : Fin n × Finset (Fin n) => blk e.1) (t := univ)
      fun e _ => mem_coe.2 (mem_univ _)
  have hweighted : ∑ β, (2 * (outNbrs T β).card + 1) * A β =
      ∑ e ∈ H, (2 * (C e.1).card + 1) := by
    rw [← sum_fiberwise_of_maps_to (g := fun e : Fin n × Finset (Fin n) => blk e.1) (t := univ)
      fun e _ => mem_univ _]
    refine sum_congr rfl fun β _ => ?_
    rw [sum_congr rfl fun e he => by rw [hCcard, (mem_filter.1 he).2], sum_const, smul_eq_mul,
      mul_comm]
  have hHsub : H ⊆ (G \ affineSeed a b).filter fun e => ¬ IsEasy a b C e :=
    fun e he => mem_filter.2 ⟨(mem_filter.1 he).1, (mem_filter.1 he).2.2⟩
  calc H.card ^ 2 = (∑ β, A β) ^ 2 := by rw [hHsum]
    _ ≤ K * 2 ^ (n - 1) * ∑ β, (2 * (outNbrs T β).card + 1) * A β := sq_sum_le hT A hAle
    _ = K * 2 ^ (n - 1) * ∑ e ∈ H, (2 * (C e.1).card + 1) := by rw [hweighted]
    _ ≤ K * 2 ^ (n - 1) *
        ∑ e ∈ (G \ affineSeed a b).filter (fun e => ¬ IsEasy a b C e), (2 * (C e.1).card + 1) :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset hHsub)
    _ ≤ K * 2 ^ (n - 1) * (32 * ((n - 1) * (affineSeed a b \ G).card)) :=
        Nat.mul_le_mul_left _ (sum_hard_weight_le hC hG hsf)

end BlockAffine

end MathProofs.Erdos86.Barriers
