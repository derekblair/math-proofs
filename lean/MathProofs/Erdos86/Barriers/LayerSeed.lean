import MathProofs.Erdos86.Barriers.Statements
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# PROOF.md, Theorem 3: the alternating-layer seed without deletions

The alternating-layer seed retains every edge from Hamming level `k` to `k + 1` with
`k ≡ p (mod 2)`. We prove:

* `layerSeed_squareFree` (`Theorem3_seedSquareFree`): the seed is square-free, since every square
  uses two successive transitions;
* `layerSeed_half` (`Theorem3_half`): for `n ≥ 2` it retains exactly half the cube edges;
* `layerSeed_exact` (`Theorem3_exact`): without deletions, the largest number of edges a
  square-free supergraph can add is `Σ_{k discarded} min (C(n,k), C(n,k+1))`.

For the exact formula, two added edges at a discarded transition that share an endpoint span a
square whose other two edges are seed edges, so the additions in each discarded transition form a
matching between the two levels. Conversely any family of such matchings is square-free, and
Hall's theorem on the biregular inclusion graph between consecutive levels gives a matching that
saturates the smaller level.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

section Lemmas

variable {n : ℕ}

@[simp] theorem mem_layerSeed {p : ℕ} {e : Fin n × Finset (Fin n)} :
    e ∈ layerSeed n p ↔ e.1 ∉ e.2 ∧ e.2.card % 2 = p % 2 := by
  simp [layerSeed]

theorem mk_mem_layerSeed {p : ℕ} {i : Fin n} {x : Finset (Fin n)} (hi : i ∉ x)
    (hx : x.card % 2 = p % 2) : (i, x) ∈ layerSeed n p :=
  mem_layerSeed.2 ⟨hi, hx⟩

/-- Pascal's rule for an alternating predicate of the weight. -/
theorem sum_choose_alternating (t : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ k, P (k + 1) ↔ ¬ P k) :
    ∑ k ∈ range (t + 2), (if P k then (t + 1).choose k else 0) = 2 ^ t := by
  calc ∑ k ∈ range (t + 2), (if P k then (t + 1).choose k else 0)
      = ∑ k ∈ range (t + 2), (t + 1).choose k * (if P k then 1 else 0) := by
        refine sum_congr rfl (fun k _ => ?_)
        split_ifs <;> simp
    _ = ∑ k ∈ range (t + 1), t.choose k *
          ((if P k then 1 else 0) + (if P (k + 1) then 1 else 0)) := pascal_sum t _
    _ = ∑ k ∈ range (t + 1), t.choose k := by
        refine sum_congr rfl (fun k _ => ?_)
        have : (if P k then 1 else 0) + (if P (k + 1) then 1 else 0) = 1 := by
          by_cases h : P k
          · have h' : ¬ P (k + 1) := fun h' => (hP k).1 h' h
            simp [h, h']
          · simp [h, (hP k).2 h]
        rw [this, mul_one]
    _ = 2 ^ t := Nat.sum_range_choose t

/-- Each direction of `Q_{t+2}` has `2^t` edges whose lower endpoint has a given weight parity. -/
theorem card_dir_parity (t : ℕ) (i : Fin (t + 2)) (q : ℕ) :
    (univ.filter (fun x : Finset (Fin (t + 2)) => i ∉ x ∧ x.card % 2 = q % 2)).card = 2 ^ t := by
  rw [card_dir_weight i (fun k => k % 2 = q % 2), show t + 2 - 1 = t + 1 by omega]
  exact sum_choose_alternating t _ (fun k => by constructor <;> intro h <;> omega)

theorem card_layerSeed (t p : ℕ) : (layerSeed (t + 2) p).card = (t + 2) * 2 ^ t := by
  have h : ∀ i : Fin (t + 2),
      (univ.filter (fun x : Finset (Fin (t + 2)) => (i, x) ∈ layerSeed (t + 2) p)).card = 2 ^ t := by
    intro i
    rw [← card_dir_parity t i p]
    congr 1
    ext x
    simp
  rw [card_eq_sum_dir, sum_congr rfl (fun i _ => h i)]
  simp

/-- The upper neighbours of `x` in the cube. -/
def upNbrs (x : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  xᶜ.image (fun i => insert i x)

/-- The lower neighbours of `z` in the cube. -/
def downNbrs (z : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  z.image (fun j => z.erase j)

theorem mem_upNbrs {x z : Finset (Fin n)} : z ∈ upNbrs x ↔ ∃ i, i ∉ x ∧ insert i x = z := by
  simp [upNbrs]

theorem mem_downNbrs {z x : Finset (Fin n)} : x ∈ downNbrs z ↔ ∃ j, j ∈ z ∧ z.erase j = x := by
  simp [downNbrs]

theorem card_upNbrs (x : Finset (Fin n)) : (upNbrs x).card = n - x.card := by
  rw [upNbrs, card_image_of_injOn, card_compl, Fintype.card_fin]
  intro i hi j hj hij
  have hij' : insert i x = insert j x := hij
  have hi' : i ∉ x := mem_compl.1 (mem_coe.1 hi)
  have : i ∈ insert j x := by rw [← hij']; exact mem_insert_self i x
  rcases mem_insert.1 this with h | h
  · exact h
  · exact absurd h hi'

theorem card_downNbrs (z : Finset (Fin n)) : (downNbrs z).card = z.card := by
  rw [downNbrs, card_image_of_injOn]
  intro i hi j _ hij
  have hij' : z.erase i = z.erase j := hij
  by_contra hne
  have : i ∈ z.erase j := mem_erase.2 ⟨hne, mem_coe.1 hi⟩
  rw [← hij'] at this
  exact notMem_erase i z this

/-- Hall's theorem on consecutive levels: a matching between levels `k` and `k + 1` of the cube
that saturates the smaller level. -/
theorem exists_level_matching (n k : ℕ) :
    ∃ M : Finset (Fin n × Finset (Fin n)), M ⊆ cubeEdges n ∧ (∀ e ∈ M, e.2.card = k) ∧
      Set.InjOn Prod.snd (M : Set (Fin n × Finset (Fin n))) ∧
      Set.InjOn (fun e => insert e.1 e.2) (M : Set (Fin n × Finset (Fin n))) ∧
      M.card = min (n.choose k) (n.choose (k + 1)) := by
  classical
  have hchoose := Nat.choose_succ_right_eq n k
  by_cases hk : k + 1 ≤ n - k
  · -- saturate level `k` by an injection into level `k + 1`
    have hmin : min (n.choose k) (n.choose (k + 1)) = n.choose k := by
      apply min_eq_left
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      calc n.choose k * (k + 1) ≤ n.choose k * (n - k) := Nat.mul_le_mul_left _ hk
        _ = n.choose (k + 1) * (k + 1) := hchoose.symm
    have hall : ∀ s : Finset {x : Finset (Fin n) // x.card = k},
        s.card ≤ (s.biUnion (fun x => upNbrs x.1)).card := by
      intro s
      have hdc := card_mul_le_card_mul
        (fun (x : {x : Finset (Fin n) // x.card = k}) (z : Finset (Fin n)) => z ∈ upNbrs x.1)
        (s := s) (t := s.biUnion (fun x => upNbrs x.1)) (m := n - k) (n := k + 1) ?_ ?_
      · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
        calc s.card * (k + 1) ≤ s.card * (n - k) := Nat.mul_le_mul_left _ hk
          _ ≤ _ := hdc
      · intro x hx
        calc n - k = (upNbrs x.1).card := by rw [card_upNbrs, x.2]
          _ ≤ _ := card_le_card (fun z hz => (mem_bipartiteAbove _).2 ⟨mem_biUnion.2 ⟨x, hx, hz⟩, hz⟩)
      · intro z hz
        obtain ⟨x₀, -, hz₀⟩ := mem_biUnion.1 hz
        obtain ⟨i₀, hi₀, rfl⟩ := mem_upNbrs.1 hz₀
        have hzc : (insert i₀ x₀.1).card = k + 1 := by rw [card_insert_of_notMem hi₀, x₀.2]
        calc _ ≤ (downNbrs (insert i₀ x₀.1)).card := by
              apply card_le_card_of_injOn (fun x : {x : Finset (Fin n) // x.card = k} => x.1)
              · intro x hx
                obtain ⟨-, hx'⟩ := (mem_bipartiteBelow _).1 (mem_coe.1 hx)
                obtain ⟨j, hj, hjx⟩ := mem_upNbrs.1 hx'
                refine mem_coe.2 (mem_downNbrs.2 ⟨j, ?_, ?_⟩)
                · rw [← hjx]; exact mem_insert_self j x.1
                · rw [← hjx, erase_insert hj]
              · intro x _ y _ hxy
                exact Subtype.ext hxy
          _ = k + 1 := by rw [card_downNbrs, hzc]
    obtain ⟨f, hfinj, hf⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun x : {x : Finset (Fin n) // x.card = k} => upNbrs x.1)).1 hall
    choose g hgx hgf using fun x => mem_upNbrs.1 (hf x)
    refine ⟨univ.image (fun x : {x : Finset (Fin n) // x.card = k} => (g x, x.1)),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨x, -, rfl⟩ := mem_image.1 he
      exact mem_cubeEdges.2 (hgx x)
    · intro e he
      obtain ⟨x, -, rfl⟩ := mem_image.1 he
      exact x.2
    · intro e he e' he' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
      obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 he')
      have : x = y := Subtype.ext h
      subst this
      rfl
    · intro e he e' he' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
      obtain ⟨y, -, rfl⟩ := mem_image.1 (mem_coe.1 he')
      have h' : insert (g x) x.1 = insert (g y) y.1 := h
      rw [hgf x, hgf y] at h'
      have : x = y := hfinj h'
      subst this
      rfl
    · rw [hmin, card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Prod.snd h))]
      simp
  · -- saturate level `k + 1` by an injection into level `k`
    have hk' : n - k ≤ k + 1 := by omega
    have hmin : min (n.choose k) (n.choose (k + 1)) = n.choose (k + 1) := by
      apply min_eq_right
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
      calc n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := hchoose
        _ ≤ n.choose k * (k + 1) := Nat.mul_le_mul_left _ hk'
    have hall : ∀ s : Finset {z : Finset (Fin n) // z.card = k + 1},
        s.card ≤ (s.biUnion (fun z => downNbrs z.1)).card := by
      intro s
      have hdc := card_mul_le_card_mul
        (fun (z : {z : Finset (Fin n) // z.card = k + 1}) (x : Finset (Fin n)) => x ∈ downNbrs z.1)
        (s := s) (t := s.biUnion (fun z => downNbrs z.1)) (m := k + 1) (n := n - k) ?_ ?_
      · apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
        calc s.card * (k + 1) ≤ _ := hdc
          _ ≤ _ := Nat.mul_le_mul_left _ hk'
      · intro z hz
        calc k + 1 = (downNbrs z.1).card := by rw [card_downNbrs, z.2]
          _ ≤ _ := card_le_card (fun x hx => (mem_bipartiteAbove _).2 ⟨mem_biUnion.2 ⟨z, hz, hx⟩, hx⟩)
      · intro x hx
        obtain ⟨z₀, -, hx₀⟩ := mem_biUnion.1 hx
        obtain ⟨j₀, hj₀, rfl⟩ := mem_downNbrs.1 hx₀
        have hxc : (z₀.1.erase j₀).card = k := by
          rw [card_erase_of_mem hj₀, z₀.2]
          rfl
        calc _ ≤ (upNbrs (z₀.1.erase j₀)).card := by
              apply card_le_card_of_injOn (fun z : {z : Finset (Fin n) // z.card = k + 1} => z.1)
              · intro z hz
                obtain ⟨-, hz'⟩ := (mem_bipartiteBelow _).1 (mem_coe.1 hz)
                obtain ⟨j, hj, hjz⟩ := mem_downNbrs.1 hz'
                refine mem_coe.2 (mem_upNbrs.2 ⟨j, ?_, ?_⟩)
                · rw [← hjz]; exact notMem_erase j z.1
                · rw [← hjz, insert_erase hj]
              · intro z _ w _ hzw
                exact Subtype.ext hzw
          _ = n - k := by rw [card_upNbrs, hxc]
    obtain ⟨f, hfinj, hf⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun z : {z : Finset (Fin n) // z.card = k + 1} => downNbrs z.1)).1 hall
    choose g hgz hgf using fun z => mem_downNbrs.1 (hf z)
    refine ⟨univ.image
      (fun z : {z : Finset (Fin n) // z.card = k + 1} => (g z, z.1.erase (g z))),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨z, -, rfl⟩ := mem_image.1 he
      exact mem_cubeEdges.2 (notMem_erase _ _)
    · intro e he
      obtain ⟨z, -, rfl⟩ := mem_image.1 he
      rw [card_erase_of_mem (hgz z), z.2]
      rfl
    · intro e he e' he' h
      obtain ⟨z, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
      obtain ⟨w, -, rfl⟩ := mem_image.1 (mem_coe.1 he')
      have h' : z.1.erase (g z) = w.1.erase (g w) := h
      rw [hgf z, hgf w] at h'
      have : z = w := hfinj h'
      subst this
      rfl
    · intro e he e' he' h
      obtain ⟨z, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
      obtain ⟨w, -, rfl⟩ := mem_image.1 (mem_coe.1 he')
      have h' : insert (g z) (z.1.erase (g z)) = insert (g w) (w.1.erase (g w)) := h
      rw [insert_erase (hgz z), insert_erase (hgz w)] at h'
      have : z = w := Subtype.ext h'
      subst this
      rfl
    · have hinj : Function.Injective
          (fun z : {z : Finset (Fin n) // z.card = k + 1} => (g z, z.1.erase (g z))) := by
        intro z w h
        have h' : z.1.erase (g z) = w.1.erase (g w) := congrArg Prod.snd h
        rw [hgf z, hgf w] at h'
        exact hfinj h'
      rw [hmin, card_image_of_injective _ hinj]
      simp

end Lemmas

/-- **PROOF.md, alternating-layer seed**: every square has exactly one retained transition, so the
seed is square-free. -/
theorem layerSeed_squareFree : Theorem3_seedSquareFree := by
  intro n p i j x _ hi _ hfull
  obtain ⟨h1, -, h3, -⟩ := hfull
  have h1' := (mem_layerSeed.1 h1).2
  have h3' := (mem_layerSeed.1 h3).2
  change (insert i x).card % 2 = p % 2 at h3'
  rw [card_insert_of_notMem hi] at h3'
  change x.card % 2 = p % 2 at h1'
  omega

/-- **PROOF.md, alternating-layer seed**: for `n ≥ 2` exactly half the cube edges are retained. -/
theorem layerSeed_half : Theorem3_half := by
  intro n p hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  rw [card_layerSeed, card_cubeEdges, show t + 2 - 1 = t + 1 by omega, pow_succ]
  ring

/-- **PROOF.md, Theorem 3, exact formula**: without deletions, the maximum number of edges a
square-free supergraph adds to the alternating-layer seed is
`Σ_{k discarded} min (C(n,k), C(n,k+1))`. -/
theorem layerSeed_exact : Theorem3_exact := by
  intro n p
  classical
  choose M hMsub hMlev hMlow hMup hMcard using fun k => exists_level_matching n k
  constructor
  · refine ⟨layerSeed n p ∪ ((range n).filter (fun k => k % 2 ≠ p % 2)).biUnion M,
      subset_union_left, ?_, ?_, ?_⟩
    · exact union_subset (filter_subset _ _) (biUnion_subset.2 fun k _ => hMsub k)
    · have key : ∀ (i : Fin n) (x : Finset (Fin n)),
          (i, x) ∈ layerSeed n p ∪ ((range n).filter (fun k => k % 2 ≠ p % 2)).biUnion M →
          x.card % 2 ≠ p % 2 → (i, x) ∈ M x.card := by
        intro i x he hpar
        rcases mem_union.1 he with h | h
        · exact absurd (mem_layerSeed.1 h).2 hpar
        · obtain ⟨k, -, hk⟩ := mem_biUnion.1 h
          have hlev : x.card = k := hMlev k _ hk
          rw [hlev]
          exact hk
      intro i j x hij hi hj hfull
      obtain ⟨h1, h2, h3, h4⟩ := hfull
      by_cases hx : x.card % 2 = p % 2
      · have hc : (insert i x).card % 2 ≠ p % 2 := by rw [card_insert_of_notMem hi]; omega
        have hc' : (insert j x).card % 2 ≠ p % 2 := by rw [card_insert_of_notMem hj]; omega
        have e3 := key j _ h3 hc
        have e4 := key i _ h4 hc'
        rw [card_insert_of_notMem hi] at e3
        rw [card_insert_of_notMem hj] at e4
        have := hMup (x.card + 1) (mem_coe.2 e3) (mem_coe.2 e4) (insert_comm j i x)
        exact hij (congrArg Prod.fst this).symm
      · have e1 := key i x h1 hx
        have e2 := key j x h2 hx
        have := hMlow x.card (mem_coe.2 e1) (mem_coe.2 e2) rfl
        exact hij (congrArg Prod.fst this)
    · have hsd : (layerSeed n p ∪ ((range n).filter (fun k => k % 2 ≠ p % 2)).biUnion M) \
          layerSeed n p = ((range n).filter (fun k => k % 2 ≠ p % 2)).biUnion M := by
        ext e
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact absurd h h'
          · exact h
        · intro h
          refine ⟨Or.inr h, fun hS => ?_⟩
          obtain ⟨k, hk, he⟩ := mem_biUnion.1 h
          have hpar := (mem_layerSeed.1 hS).2
          rw [hMlev k e he] at hpar
          exact (mem_filter.1 hk).2 hpar
      rw [hsd, card_biUnion]
      · exact sum_congr rfl (fun k _ => hMcard k)
      · intro k _ k' _ hkk'
        change Disjoint (M k) (M k')
        rw [disjoint_left]
        intro e he he'
        exact hkk' ((hMlev k e he).symm.trans (hMlev k' e he'))
  · rintro c ⟨G, hSG, hG, hsf, rfl⟩
    have hlev : Set.MapsTo (fun e : Fin n × Finset (Fin n) => e.2.card)
        ↑(G \ layerSeed n p) ↑((range n).filter (fun k => k % 2 ≠ p % 2)) := by
      intro e he
      obtain ⟨heG, heS⟩ := mem_sdiff.1 (mem_coe.1 he)
      have he1 : e.1 ∉ e.2 := mem_cubeEdges.1 (hG heG)
      refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 ?_, fun h => heS (mem_layerSeed.2 ⟨he1, h⟩)⟩)
      calc e.2.card < (univ : Finset (Fin n)).card :=
            card_lt_card ⟨subset_univ _, fun h => he1 (h (mem_univ _))⟩
        _ = n := by simp
    rw [card_eq_sum_card_fiberwise hlev]
    apply sum_le_sum
    intro k hk
    have hkD : k % 2 ≠ p % 2 := (mem_filter.1 hk).2
    apply le_min
    · calc _ ≤ (powersetCard k (univ : Finset (Fin n))).card := by
            apply card_le_card_of_injOn Prod.snd
            · intro e he
              exact mem_coe.2 (mem_powersetCard_univ.2 (mem_filter.1 (mem_coe.1 he)).2)
            · intro e he e' he' h
              obtain ⟨he0, hek⟩ := mem_filter.1 (mem_coe.1 he)
              obtain ⟨he0', -⟩ := mem_filter.1 (mem_coe.1 he')
              obtain ⟨heG, -⟩ := mem_sdiff.1 he0
              obtain ⟨heG', -⟩ := mem_sdiff.1 he0'
              obtain ⟨i, x⟩ := e
              obtain ⟨j, y⟩ := e'
              change x = y at h
              change x.card = k at hek
              subst h
              by_contra hne
              have hij : i ≠ j := fun h => hne (by rw [h])
              have hi : i ∉ x := mem_cubeEdges.1 (hG heG)
              have hj : j ∉ x := mem_cubeEdges.1 (hG heG')
              apply hsf i j x hij hi hj
              refine ⟨heG, heG', hSG (mk_mem_layerSeed ?_ ?_), hSG (mk_mem_layerSeed ?_ ?_)⟩
              · simp [Ne.symm hij, hj]
              · rw [card_insert_of_notMem hi, hek]; omega
              · simp [hij, hi]
              · rw [card_insert_of_notMem hj, hek]; omega
        _ = n.choose k := by simp
    · calc _ ≤ (powersetCard (k + 1) (univ : Finset (Fin n))).card := by
            apply card_le_card_of_injOn (fun e : Fin n × Finset (Fin n) => insert e.1 e.2)
            · intro e he
              obtain ⟨he0, hek⟩ := mem_filter.1 (mem_coe.1 he)
              have he1 : e.1 ∉ e.2 := mem_cubeEdges.1 (hG (mem_sdiff.1 he0).1)
              exact mem_coe.2 (mem_powersetCard_univ.2 (by rw [card_insert_of_notMem he1, hek]))
            · intro e he e' he' h
              obtain ⟨he0, hek⟩ := mem_filter.1 (mem_coe.1 he)
              obtain ⟨he0', -⟩ := mem_filter.1 (mem_coe.1 he')
              obtain ⟨heG, -⟩ := mem_sdiff.1 he0
              obtain ⟨heG', -⟩ := mem_sdiff.1 he0'
              obtain ⟨i, x⟩ := e
              obtain ⟨j, y⟩ := e'
              have hi : i ∉ x := mem_cubeEdges.1 (hG heG)
              have hj : j ∉ y := mem_cubeEdges.1 (hG heG')
              have h' : insert i x = insert j y := h
              change x.card = k at hek
              by_cases hij : i = j
              · subst hij
                have : x = y := by rw [← erase_insert hi, h', erase_insert hj]
                rw [this]
              · exfalso
                have hjx : j ∈ x := by
                  have : j ∈ insert i x := by rw [h']; exact mem_insert_self j y
                  rcases mem_insert.1 this with h'' | h''
                  · exact absurd h''.symm hij
                  · exact h''
                have hxpos : 0 < x.card := card_pos.2 ⟨j, hjx⟩
                have hwc : (x.erase j).card = x.card - 1 := card_erase_of_mem hjx
                have hiw : i ∉ x.erase j := fun h'' => hi (mem_of_mem_erase h'')
                have hjw : j ∉ x.erase j := notMem_erase j x
                apply hsf i j (x.erase j) hij hiw hjw
                refine ⟨hSG (mk_mem_layerSeed hiw ?_), hSG (mk_mem_layerSeed hjw ?_), ?_, ?_⟩
                · rw [hwc]; omega
                · rw [hwc]; omega
                · have : insert i (x.erase j) = y := by
                    rw [← erase_insert_of_ne hij, h', erase_insert hj]
                  rw [this]
                  exact heG'
                · rw [insert_erase hjx]
                  exact heG
        _ = n.choose (k + 1) := by simp

end MathProofs.Erdos86.Barriers
