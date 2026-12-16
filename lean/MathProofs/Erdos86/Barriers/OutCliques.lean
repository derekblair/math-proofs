import MathProofs.Erdos86.Barriers.SquareFreeAffine

/-!
# Out-cliques of square-free affine seeds, without deletions

The counting step of PROOF.md's unnumbered theorem on square-free affine seeds without deletions
(`Theorem5`). Let `a` have zero diagonal, let `S = S(a, b)` be square-free, and let `G ⊇ S` be a
square-free subgraph of `Q_n`. Write `m = 2^{n-1}`.

* At a vertex `v`, the directions of the additions in non-constant directions form a tournament
  (`inducesTournament_addedDirs`). Unlinked pairs (`a_{ij} = a_{ji} = 0`) are excluded by
  complements (`SquareFreeAffine.not_unlinked_at_vertex`). For a linked pair
  (`a_{ij} = a_{ji} = 1`) the two opposite edges of the square are seed edges, so the square would
  be full.
* Out-cliques (`maxOutClique`): for each direction `i`, fix a largest set `J_i` of asymmetric
  out-neighbours of `i` on which `a` induces a tournament, and put `s_i = |J_i|`. The sets `J_i`
  form a blocker system, so the additions in direction `i` number at most `m / 2^{⌊s_i/2⌋}`
  (`card_addedIn_singleton_mul_le`, from `CompleteBlocks.card_addedIn_mul_le_of_subset` with
  `D = {i}`).
* Kings (`exists_king`): a tournament on `d ≥ 1` directions has one that beats at least `(d − 1)/2`
  of the others. At a vertex with `d` additions in non-constant directions, such a direction `i`
  has `d ≤ 2 s_i + 1`, because the directions it beats there are asymmetric out-neighbours of `i`
  on which `a` induces a tournament.
* Summing (`card_addedIn_le`): with a threshold `T = 4t + 3`, each vertex has
  `d_v ≤ T + Σ (2 s_i + 1 − T)` over its additions `(i, ·)`. Summed over the vertices, the weights
  `2 s_i + 1 − T` count each addition twice, and they total at most `2m` when `n ≤ 2^t`. So the
  additions in non-constant directions number at most `(4t + 5) m`.

The single threshold `T` replaces PROOF.md's tail sum `Pr[d_v ≥ k] ≤ min(1, n 2^{−(k−3)/4})`,
split at `⌈4 log₂ n + 3⌉`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace OutCliques

open TransitiveExact TournamentCounting BlockingSquares CompleteBlocks SquareFreeAffine

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2}
  {G : Finset (Fin n × Finset (Fin n))}

/-- Whether `a` induces a tournament on a finite set of directions is decidable. -/
instance (a : Fin n → Fin n → ZMod 2) : DecidablePred (InducesTournament a) :=
  fun O => by unfold InducesTournament; infer_instance

/-! ### Largest out-cliques -/

/-- The sets of asymmetric out-neighbours of `i` on which `a` induces a tournament. -/
def outCliques (a : Fin n → Fin n → ZMod 2) (i : Fin n) : Finset (Finset (Fin n)) :=
  (asymOut a i).powerset.filter (InducesTournament a)

/-- Some out-clique of `i` is largest; the empty set is one. -/
theorem exists_maxOutClique (a : Fin n → Fin n → ZMod 2) (i : Fin n) :
    ∃ J ∈ outCliques a i, ∀ J' ∈ outCliques a i, J'.card ≤ J.card :=
  exists_max_image _ card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun j hj => absurd hj (notMem_empty j)⟩⟩

/-- A largest out-clique `J_i` of `i` (PROOF.md's `J_i`). -/
noncomputable def maxOutClique (a : Fin n → Fin n → ZMod 2) (i : Fin n) : Finset (Fin n) :=
  (exists_maxOutClique a i).choose

/-- `J_i` is an out-clique of `i`. -/
theorem maxOutClique_mem (a : Fin n → Fin n → ZMod 2) (i : Fin n) :
    maxOutClique a i ∈ outCliques a i :=
  (exists_maxOutClique a i).choose_spec.1

/-- `J_i` consists of asymmetric out-neighbours of `i`. -/
theorem maxOutClique_subset (a : Fin n → Fin n → ZMod 2) (i : Fin n) :
    maxOutClique a i ⊆ asymOut a i :=
  mem_powerset.1 (mem_filter.1 (maxOutClique_mem a i)).1

/-- `a` induces a tournament on `J_i`. -/
theorem inducesTournament_maxOutClique (a : Fin n → Fin n → ZMod 2) (i : Fin n) :
    InducesTournament a (maxOutClique a i) :=
  (mem_filter.1 (maxOutClique_mem a i)).2

/-- Every out-clique of `i` is at most as large as `J_i`. -/
theorem card_le_card_maxOutClique {i : Fin n} {J : Finset (Fin n)} (hJ : J ⊆ asymOut a i)
    (hT : InducesTournament a J) : J.card ≤ (maxOutClique a i).card :=
  (exists_maxOutClique a i).choose_spec.2 J (mem_filter.2 ⟨mem_powerset.2 hJ, hT⟩)

/-- The largest out-cliques form a blocker system. -/
theorem isBlockerSystem_maxOutClique (hdiag : ∀ k, a k k = 0) :
    IsBlockerSystem a (maxOutClique a) where
  diag := hdiag
  out i _ hj := (mem_asymOut.1 (maxOutClique_subset a i hj)).1
  back i _ hj := (mem_asymOut.1 (maxOutClique_subset a i hj)).2

/-- **One direction.** Without deletions, the additions in direction `i` number at most
`2^{n-1} / 2^{⌊s_i/2⌋}`. -/
theorem card_addedIn_singleton_mul_le (hn : 0 < n) (hdiag : ∀ k, a k k = 0)
    (hSG : affineSeed a b ⊆ G) (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) (i : Fin n) :
    (addedIn a b {i} G).card * 2 ^ ((maxOutClique a i).card / 2) ≤ 2 ^ (n - 1) :=
  card_addedIn_mul_le_of_subset hn (isBlockerSystem_maxOutClique hdiag)
    (inducesTournament_maxOutClique a i)
    (fun _ hj _ hk hjk => absurd ((mem_singleton.1 hj).trans (mem_singleton.1 hk).symm) hjk)
    hSG hG hsf fun j hj => by rw [mem_singleton.1 hj]

/-! ### Kings of tournaments -/

/-- In a tournament on `I`, the out-degrees sum to `|I| (|I| − 1) / 2`. -/
theorem two_mul_sum_card_filter (hdiag : ∀ k, a k k = 0) {I : Finset (Fin n)}
    (hI : InducesTournament a I) :
    2 * ∑ i ∈ I, (I.filter fun j => a i j = 1).card = I.card * (I.card - 1) := by
  have hin : ∑ i ∈ I, (I.filter fun j => a j i = 1).card =
      ∑ i ∈ I, (I.filter fun j => a i j = 1).card := by
    simp only [card_filter]
    exact sum_comm
  have hpair : ∀ i ∈ I, (I.filter fun j => a i j = 1).card +
      (I.filter fun j => a j i = 1).card = I.card - 1 := by
    intro i hi
    have hdisj : Disjoint (I.filter fun j => a i j = 1) (I.filter fun j => a j i = 1) := by
      rw [disjoint_filter]
      intro j hj h1 h2
      have hne : i ≠ j := by
        rintro rfl
        rw [hdiag] at h1
        exact absurd h1 (by decide)
      have ht := hI i hi j hj hne
      rw [h1, h2] at ht
      exact absurd ht (by decide)
    rw [← card_union_of_disjoint hdisj, ← card_erase_of_mem hi]
    congr 1
    ext j
    simp only [mem_union, mem_filter, mem_erase]
    constructor
    · rintro (⟨hj, h⟩ | ⟨hj, h⟩)
      · refine ⟨?_, hj⟩
        rintro rfl
        rw [hdiag] at h
        exact absurd h (by decide)
      · refine ⟨?_, hj⟩
        rintro rfl
        rw [hdiag] at h
        exact absurd h (by decide)
    · rintro ⟨hne, hj⟩
      have ht := hI i hi j hj (Ne.symm hne)
      rcases zmod2_cases (a i j) with h | h
      · right
        rw [h, zero_add] at ht
        exact ⟨hj, ht⟩
      · left
        exact ⟨hj, h⟩
  calc 2 * ∑ i ∈ I, (I.filter fun j => a i j = 1).card
      = ∑ i ∈ I, ((I.filter fun j => a i j = 1).card + (I.filter fun j => a j i = 1).card) := by
        rw [sum_add_distrib, hin, two_mul]
    _ = ∑ _i ∈ I, (I.card - 1) := sum_congr rfl hpair
    _ = I.card * (I.card - 1) := by rw [sum_const, smul_eq_mul]

/-- **A king.** In a tournament on a nonempty set `I`, some `i ∈ I` beats at least
`(|I| − 1)/2` members of `I`. -/
theorem exists_king (hdiag : ∀ k, a k k = 0) {I : Finset (Fin n)} (hI : InducesTournament a I)
    (hne : I.Nonempty) : ∃ i ∈ I, I.card ≤ 2 * (I.filter fun j => a i j = 1).card + 1 := by
  by_contra h
  have h' : ∀ i ∈ I, 2 * (I.filter fun j => a i j = 1).card + 1 < I.card :=
    fun i hi => not_le.mp fun hle => h ⟨i, hi, hle⟩
  have hlt := sum_lt_sum_of_nonempty hne h'
  rw [sum_add_distrib, ← mul_sum, two_mul_sum_card_filter hdiag hI, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one] at hlt
  obtain ⟨c, hc⟩ : ∃ c, I.card = c + 1 := ⟨I.card - 1, by have := card_pos.2 hne; omega⟩
  rw [hc, Nat.add_sub_cancel] at hlt
  nlinarith

/-! ### Additions at a vertex -/

/-- The directions of the additions in non-constant directions at the vertex `v`. -/
def addedDirs (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2)
    (G : Finset (Fin n × Finset (Fin n))) (v : Finset (Fin n)) : Finset (Fin n) :=
  (addedAt a b (nonconstDirs a) G v).image Prod.fst

/-- `i` is an added direction at `v` when the edge `(i, v \ {i})` of `G` is a non-seed edge in a
non-constant direction. -/
theorem mem_addedDirs {v : Finset (Fin n)} {i : Fin n} :
    i ∈ addedDirs a b G v ↔
      (i, v.erase i) ∈ G ∧ (i, v.erase i) ∉ affineSeed a b ∧ i ∈ nonconstDirs a := by
  simp only [addedDirs, mem_image, mem_addedAt]
  constructor
  · rintro ⟨⟨j, x⟩, ⟨hG, hS, hD, hx⟩, rfl⟩
    dsimp only at hx ⊢
    subst hx
    exact ⟨hG, hS, hD⟩
  · rintro ⟨hG, hS, hD⟩
    exact ⟨(i, v.erase i), ⟨hG, hS, hD, rfl⟩, rfl⟩

/-- An addition at `v` is determined by its direction. -/
theorem card_addedDirs (v : Finset (Fin n)) :
    (addedDirs a b G v).card = (addedAt a b (nonconstDirs a) G v).card := by
  refine card_image_of_injOn fun e he e' he' h => ?_
  rw [mem_coe, mem_addedAt] at he he'
  exact Prod.ext h (by rw [← he.2.2.2, ← he'.2.2.2, h])

/-- **The additions at a vertex form a tournament.** Without deletions, `a` induces a tournament
on the directions of the additions in non-constant directions at any vertex. -/
theorem inducesTournament_addedDirs (hdiag : ∀ k, a k k = 0) (hsfS : SquareFree (affineSeed a b))
    (hSG : affineSeed a b ⊆ G) (hsf : SquareFree G) (v : Finset (Fin n)) :
    InducesTournament a (addedDirs a b G v) := by
  intro i hi j hj hij
  rw [mem_addedDirs] at hi hj
  rcases zmod2_cases (a i j) with h1 | h1 <;> rcases zmod2_cases (a j i) with h2 | h2
  · exact (not_unlinked_at_vertex hdiag hsfS hij h1 h2 (mem_nonconstDirs.1 hi.2.2)
      (mem_nonconstDirs.1 hj.2.2) hi.2.1 hj.2.1).elim
  · rw [h1, h2]
    decide
  · rw [h1, h2]
    decide
  · exact (not_full_at_vertex hsf hij v hi.1 hj.1
      (hSG (flip_mem_affineSeed hij h1 (notMem_erase i v) hi.2.1))
      (hSG (flip_mem_affineSeed (Ne.symm hij) h2 (notMem_erase j v) hj.2.1))).elim

/-- **The vertex bound.** Without deletions, a vertex with `d` additions in non-constant
directions has `d ≤ T + Σ (2 s_i + 1 − T)` over those additions `(i, ·)`, for any threshold
`T`. -/
theorem card_addedAt_le (hdiag : ∀ k, a k k = 0) (hsfS : SquareFree (affineSeed a b))
    (hSG : affineSeed a b ⊆ G) (hsf : SquareFree G) (T : ℕ) (v : Finset (Fin n)) :
    (addedAt a b (nonconstDirs a) G v).card ≤
      T + ∑ e ∈ addedAt a b (nonconstDirs a) G v, (2 * (maxOutClique a e.1).card + 1 - T) := by
  rw [← card_addedDirs]
  have hI := inducesTournament_addedDirs hdiag hsfS hSG hsf v
  rcases (addedDirs a b G v).eq_empty_or_nonempty with h0 | hne
  · rw [h0, card_empty]
    exact Nat.zero_le _
  obtain ⟨i, hi, hking⟩ := exists_king hdiag hI hne
  have hN : ((addedDirs a b G v).filter fun j => a i j = 1).card ≤
      (maxOutClique a i).card := by
    refine card_le_card_maxOutClique (fun j hj => ?_)
      fun j hj k hk hjk => hI j (mem_filter.1 hj).1 k (mem_filter.1 hk).1 hjk
    rw [mem_filter] at hj
    have hne : i ≠ j := by
      rintro rfl
      rw [hdiag] at hj
      exact absurd hj.2 (by decide)
    have ht := hI i hi j hj.1 hne
    rw [hj.2] at ht
    refine mem_asymOut.2 ⟨hj.2, ?_⟩
    rcases zmod2_cases (a j i) with h | h
    · exact h
    · rw [h] at ht
      exact absurd ht (by decide)
  have he : (i, v.erase i) ∈ addedAt a b (nonconstDirs a) G v := by
    rw [mem_addedDirs] at hi
    exact mem_addedAt.2 ⟨hi.1, hi.2.1, hi.2.2, rfl⟩
  have hw := single_le_sum
    (f := fun e : Fin n × Finset (Fin n) => 2 * (maxOutClique a e.1).card + 1 - T)
    (fun _ _ => Nat.zero_le _) he
  dsimp only at hw
  omega

/-! ### Summing over the vertices -/

/-- `2 u ≤ 2^u`. -/
theorem two_mul_le_two_pow (u : ℕ) : 2 * u ≤ 2 ^ u := by
  induction u with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · rw [pow_succ]
      omega

/-- The weight of one direction: if `A · 2^{⌊s/2⌋} ≤ M`, then
`A · (2 s + 1 − (4 t + 3)) · 2^t ≤ 2 M`. -/
theorem mul_weight_mul_le {A s t M : ℕ} (h : A * 2 ^ (s / 2) ≤ M) :
    A * (2 * s + 1 - (4 * t + 3)) * 2 ^ t ≤ 2 * M := by
  rcases Nat.lt_or_ge t (s / 2) with hlt | hge
  · obtain ⟨u, hu⟩ : ∃ u, s / 2 = t + u := ⟨s / 2 - t, by omega⟩
    have h1 : 2 * s + 1 - (4 * t + 3) ≤ 4 * u := by omega
    have h2 := two_mul_le_two_pow u
    calc A * (2 * s + 1 - (4 * t + 3)) * 2 ^ t ≤ A * (4 * u) * 2 ^ t :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ = 2 * (A * (2 * u * 2 ^ t)) := by ring
      _ ≤ 2 * (A * (2 ^ u * 2 ^ t)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))
      _ = 2 * (A * 2 ^ (s / 2)) := by rw [hu, pow_add, mul_comm (2 ^ t)]
      _ ≤ 2 * M := Nat.mul_le_mul_left _ h
  · have h0 : 2 * s + 1 - (4 * t + 3) = 0 := by omega
    rw [h0, mul_zero, zero_mul]
    exact Nat.zero_le _

/-- **Additions in non-constant directions.** Without deletions, if `n ≤ 2^t`, there are at most
`(4 t + 5) 2^{n-1}` additions in non-constant directions. -/
theorem card_addedIn_le (hn : 0 < n) (hdiag : ∀ k, a k k = 0)
    (hsfS : SquareFree (affineSeed a b)) (hSG : affineSeed a b ⊆ G) (hG : G ⊆ cubeEdges n)
    (hsf : SquareFree G) {t : ℕ} (ht : n ≤ 2 ^ t) :
    (addedIn a b (nonconstDirs a) G).card ≤ (4 * t + 5) * 2 ^ (n - 1) := by
  set A := addedIn a b (nonconstDirs a) G with hA
  have h2n : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hvert : 2 * A.card ≤ 2 ^ n * (4 * t + 3) +
      2 * ∑ e ∈ A, (2 * (maxOutClique a e.1).card + 1 - (4 * t + 3)) := by
    calc 2 * A.card = ∑ v : Finset (Fin n), (addedAt a b (nonconstDirs a) G v).card :=
          (sum_card_addedAt hG).symm
      _ ≤ ∑ v : Finset (Fin n), ((4 * t + 3) + ∑ e ∈ addedAt a b (nonconstDirs a) G v,
            (2 * (maxOutClique a e.1).card + 1 - (4 * t + 3))) :=
          sum_le_sum fun v _ => card_addedAt_le hdiag hsfS hSG hsf _ v
      _ = 2 ^ n * (4 * t + 3) +
            2 * ∑ e ∈ A, (2 * (maxOutClique a e.1).card + 1 - (4 * t + 3)) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_finset, Fintype.card_fin,
            smul_eq_mul, sum_sum_addedAt hG]
  have hone : ∀ i, (A.filter fun e => e.1 = i).card * 2 ^ ((maxOutClique a i).card / 2) ≤
      2 ^ (n - 1) := by
    intro i
    have hsub : (A.filter fun e => e.1 = i) ⊆ addedIn a b {i} G := fun e he => by
      rw [mem_filter] at he
      exact mem_filter.2 ⟨(mem_filter.1 he.1).1, mem_singleton.2 he.2⟩
    exact (Nat.mul_le_mul_right _ (card_le_card hsub)).trans
      (card_addedIn_singleton_mul_le hn hdiag hSG hG hsf i)
  have hfib : ∑ e ∈ A, (2 * (maxOutClique a e.1).card + 1 - (4 * t + 3)) =
      ∑ i, (A.filter fun e => e.1 = i).card *
        (2 * (maxOutClique a i).card + 1 - (4 * t + 3)) := by
    rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := univ) fun e _ => mem_univ _]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, smul_eq_mul]
  have hdir : (∑ e ∈ A, (2 * (maxOutClique a e.1).card + 1 - (4 * t + 3))) * 2 ^ t ≤
      2 * 2 ^ (n - 1) * 2 ^ t := by
    calc (∑ e ∈ A, (2 * (maxOutClique a e.1).card + 1 - (4 * t + 3))) * 2 ^ t
        = ∑ i, (A.filter fun e => e.1 = i).card *
            (2 * (maxOutClique a i).card + 1 - (4 * t + 3)) * 2 ^ t := by rw [hfib, sum_mul]
      _ ≤ ∑ _i : Fin n, 2 * 2 ^ (n - 1) := sum_le_sum fun i _ => mul_weight_mul_le (hone i)
      _ = n * (2 * 2 ^ (n - 1)) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ 2 ^ t * (2 * 2 ^ (n - 1)) := Nat.mul_le_mul_right _ ht
      _ = 2 * 2 ^ (n - 1) * 2 ^ t := by ring
  have hdir' := Nat.le_of_mul_le_mul_right hdir (by positivity)
  rw [h2n] at hvert
  have key : 2 * A.card ≤ 2 * ((4 * t + 5) * 2 ^ (n - 1)) := by
    calc 2 * A.card ≤ 2 * 2 ^ (n - 1) * (4 * t + 3) +
          2 * ∑ e ∈ A, (2 * (maxOutClique a e.1).card + 1 - (4 * t + 3)) := hvert
      _ ≤ 2 * 2 ^ (n - 1) * (4 * t + 3) + 2 * (2 * 2 ^ (n - 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hdir') _
      _ = 2 * ((4 * t + 5) * 2 ^ (n - 1)) := by ring
  omega

end OutCliques

end MathProofs.Erdos86.Barriers
