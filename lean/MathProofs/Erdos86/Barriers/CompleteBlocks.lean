import MathProofs.Erdos86.Barriers.BlockingSquares
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Complete blocks of affine seeds

Call two directions `i ≠ j` linked when `a_{ij} = a_{ji} = 1`. In a square of `Q_n` on two linked
directions, flipping bit `j` changes `f_i` and flipping bit `i` changes `f_j`, so each of the two
directions has exactly one seed edge in the square (`flip_mem_affineSeed`). Two added edges of `G`
in linked directions with a common vertex are therefore the two non-seed edges of their square,
whose other two edges are seed edges; as `G` is square-free, one of those is deleted
(`not_full_at_vertex`). A set `D` of directions is complete for `a` when any two of its
directions are linked: `a_{ij} = 1` for distinct `i, j ∈ D`.

This is the layer-seed argument of PROOF.md Theorem 3 (`LayerDensity`), for any complete block of
any affine seed; PROOF.md Theorem 4 applies it to the blocks of a block-affine seed. Write `A_D`
for the additions and `R_D` for the deletions in directions of `D`, and `a_v` for the additions in
directions of `D` at the vertex `v`.

* `sum_card_linkedAt_le`: the ordered pairs of additions in linked directions of `D` at a common
  vertex number at most `2 |D| R_D`. Such a pair is coded by a deleted edge of its square, the
  other direction of the square and an orientation bit; the code is injective
  (`pairCode_injOn`). In a complete block every pair is linked, so
  `Σ_v a_v (a_v − 1) ≤ 2 |D| R_D` (`sum_card_offDiag_addedAt_le`).
* `card_addedIn_sq_le`: `A_D² ≤ 2^{n-1} (|D| R_D + A_D)`, by Cauchy–Schwarz over the `2^n`
  vertices.
* `card_addedIn_mul_le_of_subset`: with no deletions, if the directions of `D` share the blocker
  set `C i₀` of a blocker system, the additions in `D` avoid the vertices where some `f_j`,
  `j ∈ C i₀`, equals `1` and form a matching, so `A_D · 2^{⌊|C i₀|/2⌋} ≤ 2^{n-1}`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace CompleteBlocks

open TransitiveExact BlockingSquares

variable {n : ℕ} {a : Fin n → Fin n → ZMod 2} {b : Fin n → ZMod 2} {D : Finset (Fin n)}
  {G : Finset (Fin n × Finset (Fin n))}

/-- `a` is complete on `D`: `a_{ij} = 1` for distinct `i, j ∈ D`. -/
def IsCompleteOn (a : Fin n → Fin n → ZMod 2) (D : Finset (Fin n)) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → a i j = 1

theorem flipCoord_injective (c : Fin n) : Function.Injective (flipCoord c) := fun u u' h => by
  simpa only [flip_flip] using congrArg (flipCoord c) h

/-- The edges `(i, x)` and `(i, x △ {j})` are the two `i`-edges of the `(i, j)`-square with lower
corner `x \ {j}`. -/
theorem mem_of_mem_flip {i j : Fin n} {x : Finset (Fin n)} (h1 : (i, x) ∈ G)
    (h2 : (i, flipCoord j x) ∈ G) : (i, x.erase j) ∈ G ∧ (i, insert j (x.erase j)) ∈ G := by
  by_cases hj : j ∈ x
  · have hf : flipCoord j x = x.erase j := by simp [flipCoord, hj]
    rw [hf] at h2
    exact ⟨h2, by rw [insert_erase hj]; exact h1⟩
  · have hf : flipCoord j x = insert j x := by simp [flipCoord, hj]
    rw [hf] at h2
    rw [erase_eq_of_notMem hj]
    exact ⟨h1, h2⟩

/-- The edges in directions `i ≠ j` at a vertex `v`, with the opposite edges of their square, are
the four edges of that square; they are not all in a square-free `G`. -/
theorem not_full_at_vertex (hsf : SquareFree G) {i j : Fin n} (hij : i ≠ j) (v : Finset (Fin n))
    (h1 : (i, v.erase i) ∈ G) (h2 : (j, v.erase j) ∈ G) (h3 : (i, flipCoord j (v.erase i)) ∈ G)
    (h4 : (j, flipCoord i (v.erase j)) ∈ G) : False := by
  have hi := mem_of_mem_flip h1 h3
  have hj := mem_of_mem_flip h2 h4
  rw [erase_right_comm] at hj
  have hiz : i ∉ (v.erase i).erase j := fun h => notMem_erase i v (mem_of_mem_erase h)
  exact hsf i j ((v.erase i).erase j) hij hiz (notMem_erase j _) ⟨hi.1, hj.1, hj.2, hi.2⟩

/-! ### Additions at a vertex -/

/-- The additions of `G` (edges of `G \ S(a, b)`) in directions of `D`. -/
def addedIn (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (D : Finset (Fin n))
    (G : Finset (Fin n × Finset (Fin n))) : Finset (Fin n × Finset (Fin n)) :=
  (G \ affineSeed a b).filter fun e => e.1 ∈ D

/-- The additions in directions of `D` at the vertex `v`: the edges `(i, x)` with
`v \ {i} = x`. -/
def addedAt (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (D : Finset (Fin n))
    (G : Finset (Fin n × Finset (Fin n))) (v : Finset (Fin n)) :
    Finset (Fin n × Finset (Fin n)) :=
  (addedIn a b D G).filter fun e => v.erase e.1 = e.2

theorem mem_addedAt {v : Finset (Fin n)} {e : Fin n × Finset (Fin n)} :
    e ∈ addedAt a b D G v ↔ e ∈ G ∧ e ∉ affineSeed a b ∧ e.1 ∈ D ∧ v.erase e.1 = e.2 := by
  simp only [addedAt, addedIn, mem_filter, mem_sdiff, and_assoc]

/-- Every addition has exactly two endpoints. -/
theorem card_endpoints (hG : G ⊆ cubeEdges n) {e : Fin n × Finset (Fin n)}
    (he : e ∈ addedIn a b D G) :
    ((univ : Finset (Finset (Fin n))).bipartiteBelow
      (fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => v.erase e.1 = e.2) e).card = 2 := by
  have he1 : e.1 ∉ e.2 := mem_cubeEdges.1 (hG (mem_sdiff.1 (mem_filter.1 he).1).1)
  have : (univ : Finset (Finset (Fin n))).bipartiteBelow
      (fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => v.erase e.1 = e.2) e =
      {e.2, insert e.1 e.2} := by
    ext v
    simp only [bipartiteBelow, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · exact eq_or_eq_insert_of_erase_eq
    · rintro (rfl | rfl)
      · exact erase_eq_of_notMem he1
      · exact erase_insert he1
  rw [this, card_pair]
  intro h
  exact he1 (h ▸ mem_insert_self e.1 e.2)

/-- **Weighted handshake.** Summing a weight over the additions at every vertex counts each
addition twice, once at each endpoint. -/
theorem sum_sum_addedAt (hG : G ⊆ cubeEdges n) (w : Fin n × Finset (Fin n) → ℕ) :
    ∑ v : Finset (Fin n), ∑ e ∈ addedAt a b D G v, w e = 2 * ∑ e ∈ addedIn a b D G, w e := by
  have h := sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow
    (s := (univ : Finset (Finset (Fin n)))) (t := addedIn a b D G)
    (r := fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => v.erase e.1 = e.2)
    (fun _ e => w e)
  have h1 : ∀ v, addedAt a b D G v = (addedIn a b D G).bipartiteAbove
      (fun (v : Finset (Fin n)) (e : Fin n × Finset (Fin n)) => v.erase e.1 = e.2) v :=
    fun v => rfl
  simp only [h1]
  rw [h, mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_const, card_endpoints hG he, smul_eq_mul]

/-- Handshake: every addition has two endpoints. -/
theorem sum_card_addedAt (hG : G ⊆ cubeEdges n) :
    ∑ v : Finset (Fin n), (addedAt a b D G v).card = 2 * (addedIn a b D G).card := by
  simpa using sum_sum_addedAt (a := a) (b := b) (D := D) hG fun _ => 1

/-! ### Pairs of additions at a common vertex -/

/-- The ordered pairs of distinct additions in directions of `D` at the vertex `v` whose
directions `i, j` are linked: `a_{ij} = a_{ji} = 1`. -/
def linkedAt (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (D : Finset (Fin n))
    (G : Finset (Fin n × Finset (Fin n))) (v : Finset (Fin n)) :
    Finset ((Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n))) :=
  (addedAt a b D G v).offDiag.filter fun p => a p.1.1 p.2.1 = 1 ∧ a p.2.1 p.1.1 = 1

/-- The linked pairs of additions in directions of `D`, over all vertices. -/
def pairsAt (a : Fin n → Fin n → ZMod 2) (b : Fin n → ZMod 2) (D : Finset (Fin n))
    (G : Finset (Fin n × Finset (Fin n))) :
    Finset ((_ : Finset (Fin n)) × (Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n))) :=
  univ.sigma fun v => linkedAt a b D G v

/-- The code of an ordered pair `(e, e')` of additions in directions `i ≠ j` at the vertex `v`: a
missing edge among the opposite `i`-edge and the opposite `j`-edge of their square, the other
direction of the square, and an orientation bit. -/
def pairCode (G : Finset (Fin n × Finset (Fin n)))
    (t : (_ : Finset (Fin n)) × (Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n))) :
    (Fin n × Finset (Fin n)) × Fin n × Bool :=
  if (t.2.1.1, flipCoord t.2.2.1 t.2.1.2) ∉ G then
    ((t.2.1.1, flipCoord t.2.2.1 t.2.1.2), t.2.2.1, false)
  else ((t.2.2.1, flipCoord t.2.1.1 t.2.2.2), t.2.1.1, true)

/-- The code of a linked pair of additions is a deleted seed edge in a direction of `D`, with a
direction of `D` and a bit. -/
theorem pairCode_mem (hsf : SquareFree G)
    {t : (_ : Finset (Fin n)) × (Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n))}
    (ht : t ∈ pairsAt a b D G) :
    pairCode G t ∈
      ((affineSeed a b \ G).filter fun d => d.1 ∈ D) ×ˢ (D ×ˢ (univ : Finset Bool)) := by
  obtain ⟨v, ⟨i, x⟩, ⟨j, y⟩⟩ := t
  simp only [pairsAt, linkedAt, mem_sigma, mem_univ, true_and, mem_filter, mem_offDiag,
    mem_addedAt] at ht
  obtain ⟨⟨⟨hiG, hiS, hiD, hx⟩, ⟨hjG, hjS, hjD, hy⟩, hne⟩, haij, haji⟩ := ht
  subst hx
  subst hy
  have hij : i ≠ j := fun h => hne (by rw [h])
  have ho : (i, flipCoord j (v.erase i)) ∈ affineSeed a b :=
    flip_mem_affineSeed hij haij (notMem_erase i v) hiS
  have ho' : (j, flipCoord i (v.erase j)) ∈ affineSeed a b :=
    flip_mem_affineSeed (Ne.symm hij) haji (notMem_erase j v) hjS
  by_cases h : (i, flipCoord j (v.erase i)) ∈ G
  · have h' : (j, flipCoord i (v.erase j)) ∉ G := fun h' =>
      not_full_at_vertex hsf hij v hiG hjG h h'
    have hc : pairCode G ⟨v, ((i, v.erase i), (j, v.erase j))⟩ =
        ((j, flipCoord i (v.erase j)), i, true) := by simp [pairCode, h]
    rw [hc]
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨ho', h'⟩, hjD⟩,
      mem_product.2 ⟨hiD, mem_univ _⟩⟩
  · have hc : pairCode G ⟨v, ((i, v.erase i), (j, v.erase j))⟩ =
        ((i, flipCoord j (v.erase i)), j, false) := by simp [pairCode, h]
    rw [hc]
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨ho, h⟩, hiD⟩,
      mem_product.2 ⟨hjD, mem_univ _⟩⟩

/-- The code is injective on linked pairs of additions: the coded edge and direction fix the
square and one of the two additions; the other addition is the non-seed edge of the other
direction at an endpoint of the first. -/
theorem pairCode_injOn : Set.InjOn (pairCode G) (pairsAt a b D G : Set _) := by
  intro t ht t₂ ht₂ heq
  obtain ⟨v, ⟨i, x⟩, ⟨j, y⟩⟩ := t
  obtain ⟨w, ⟨k, x₂⟩, ⟨l, y₂⟩⟩ := t₂
  rw [mem_coe] at ht ht₂
  simp only [pairsAt, linkedAt, mem_sigma, mem_univ, true_and, mem_filter, mem_offDiag,
    mem_addedAt] at ht ht₂
  obtain ⟨⟨⟨-, hiS, -, hx⟩, ⟨-, hjS, -, hy⟩, hne⟩, haij, haji⟩ := ht
  obtain ⟨⟨⟨-, hkS, -, hx₂⟩, ⟨-, hlS, -, hy₂⟩, -⟩, -⟩ := ht₂
  subst hx
  subst hy
  subst hx₂
  subst hy₂
  have hij : i ≠ j := fun h => hne (by rw [h])
  have ho : (i, flipCoord j (v.erase i)) ∈ affineSeed a b :=
    flip_mem_affineSeed hij haij (notMem_erase i v) hiS
  have ho' : (j, flipCoord i (v.erase j)) ∈ affineSeed a b :=
    flip_mem_affineSeed (Ne.symm hij) haji (notMem_erase j v) hjS
  by_cases h : (i, flipCoord j (v.erase i)) ∈ G
  · have hc : pairCode G ⟨v, ((i, v.erase i), (j, v.erase j))⟩ =
        ((j, flipCoord i (v.erase j)), i, true) := by simp [pairCode, h]
    by_cases h₂ : (k, flipCoord l (w.erase k)) ∈ G
    · have hc₂ : pairCode G ⟨w, ((k, w.erase k), (l, w.erase l))⟩ =
          ((l, flipCoord k (w.erase l)), k, true) := by simp [pairCode, h₂]
      rw [hc, hc₂] at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨hjl, hyy⟩, hik, -⟩ := heq
      subst hjl
      subst hik
      rcases eq_or_eq_flip_of_erase_eq (flipCoord_injective i hyy) with hw | hw
      · subst hw
        rfl
      · exfalso
        apply hkS
        rw [hw, erase_flip_of_ne hij]
        exact ho
    · have hc₂ : pairCode G ⟨w, ((k, w.erase k), (l, w.erase l))⟩ =
          ((k, flipCoord l (w.erase k)), l, false) := by simp [pairCode, h₂]
      rw [hc, hc₂] at heq
      simp at heq
  · have hc : pairCode G ⟨v, ((i, v.erase i), (j, v.erase j))⟩ =
        ((i, flipCoord j (v.erase i)), j, false) := by simp [pairCode, h]
    by_cases h₂ : (k, flipCoord l (w.erase k)) ∈ G
    · have hc₂ : pairCode G ⟨w, ((k, w.erase k), (l, w.erase l))⟩ =
          ((l, flipCoord k (w.erase l)), k, true) := by simp [pairCode, h₂]
      rw [hc, hc₂] at heq
      simp at heq
    · have hc₂ : pairCode G ⟨w, ((k, w.erase k), (l, w.erase l))⟩ =
          ((k, flipCoord l (w.erase k)), l, false) := by simp [pairCode, h₂]
      rw [hc, hc₂] at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨hik, hxx⟩, hjl, -⟩ := heq
      subst hik
      subst hjl
      rcases eq_or_eq_flip_of_erase_eq (flipCoord_injective j hxx) with hw | hw
      · subst hw
        rfl
      · exfalso
        apply hlS
        rw [hw, erase_flip_of_ne (Ne.symm hij)]
        exact ho'

/-- **Linked pairs at a vertex.** The ordered pairs of additions in linked directions of `D` at
a common vertex number at most `2 |D| R_D`. -/
theorem sum_card_linkedAt_le (hsf : SquareFree G) :
    ∑ v : Finset (Fin n), (linkedAt a b D G v).card ≤
      ((affineSeed a b \ G).filter fun d => d.1 ∈ D).card * (D.card * 2) := by
  rw [← card_sigma]
  calc (univ.sigma fun v => linkedAt a b D G v).card
      ≤ (((affineSeed a b \ G).filter fun d => d.1 ∈ D) ×ˢ
          (D ×ˢ (univ : Finset Bool))).card :=
        card_le_card_of_injOn (pairCode G)
          (fun t ht => mem_coe.2 (pairCode_mem hsf (mem_coe.1 ht))) pairCode_injOn
    _ = ((affineSeed a b \ G).filter fun d => d.1 ∈ D).card * (D.card * 2) := by
        rw [card_product, card_product, card_univ, Fintype.card_bool]

/-- Two distinct additions at a common vertex have distinct directions. -/
theorem fst_ne_of_mem_offDiag {v : Finset (Fin n)}
    {p : (Fin n × Finset (Fin n)) × (Fin n × Finset (Fin n))}
    (hp : p ∈ (addedAt a b D G v).offDiag) : p.1.1 ≠ p.2.1 := by
  rw [mem_offDiag, mem_addedAt, mem_addedAt] at hp
  obtain ⟨⟨-, -, -, hx⟩, ⟨-, -, -, hy⟩, hne⟩ := hp
  intro h
  exact hne (Prod.ext h (by rw [← hx, ← hy, h]))

/-- In a complete block every pair of additions at a common vertex is linked. -/
theorem linkedAt_eq_offDiag (hD : IsCompleteOn a D) (v : Finset (Fin n)) :
    linkedAt a b D G v = (addedAt a b D G v).offDiag := by
  refine filter_true_of_mem fun p hp => ?_
  have hij := fst_ne_of_mem_offDiag hp
  rw [mem_offDiag, mem_addedAt, mem_addedAt] at hp
  exact ⟨hD _ hp.1.2.2.1 _ hp.2.1.2.2.1 hij, hD _ hp.2.1.2.2.1 _ hp.1.2.2.1 hij.symm⟩

/-- **Pairs at a vertex in a complete block.** `Σ_v a_v (a_v − 1) ≤ 2 |D| R_D`. -/
theorem sum_card_offDiag_addedAt_le (hD : IsCompleteOn a D) (hsf : SquareFree G) :
    ∑ v : Finset (Fin n), (addedAt a b D G v).offDiag.card ≤
      ((affineSeed a b \ G).filter fun d => d.1 ∈ D).card * (D.card * 2) := by
  simp only [← linkedAt_eq_offDiag (b := b) (G := G) hD]
  exact sum_card_linkedAt_le hsf

/-- **The layer argument in a complete block.** `A_D² ≤ 2^{n-1} (|D| R_D + A_D)`. -/
theorem card_addedIn_sq_le (hn : 0 < n) (hD : IsCompleteOn a D) (hG : G ⊆ cubeEdges n)
    (hsf : SquareFree G) :
    (addedIn a b D G).card ^ 2 ≤ 2 ^ (n - 1) *
      (D.card * ((affineSeed a b \ G).filter fun d => d.1 ∈ D).card + (addedIn a b D G).card) := by
  have hoff := sum_card_offDiag_addedAt_le (b := b) hD hsf
  set A := (addedIn a b D G).card with hA
  set R := ((affineSeed a b \ G).filter fun d => d.1 ∈ D).card with hR
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Finset (Fin n))))
    (f := fun v => (addedAt a b D G v).card)
  rw [sum_card_addedAt hG] at hcs
  have hsq : ∀ v : Finset (Fin n), (addedAt a b D G v).card ^ 2 =
      (addedAt a b D G v).offDiag.card + (addedAt a b D G v).card := by
    intro v
    rw [offDiag_card, sq]
    have : (addedAt a b D G v).card ≤ (addedAt a b D G v).card * (addedAt a b D G v).card :=
      Nat.le_mul_self _
    omega
  rw [sum_congr rfl (fun v _ => hsq v), sum_add_distrib, sum_card_addedAt hG] at hcs
  have hcard : (univ : Finset (Finset (Fin n))).card = 2 * 2 ^ (n - 1) := by
    rw [card_univ, Fintype.card_finset, Fintype.card_fin, ← pow_succ']
    congr 1
    omega
  rw [hcard] at hcs
  have h4 : 4 * A ^ 2 ≤ 4 * (2 ^ (n - 1) * (D.card * R + A)) := by
    calc 4 * A ^ 2 = (2 * A) ^ 2 := by ring
      _ ≤ 2 * 2 ^ (n - 1) *
          (∑ v : Finset (Fin n), (addedAt a b D G v).offDiag.card + 2 * A) := hcs
      _ ≤ 2 * 2 ^ (n - 1) * (R * (D.card * 2) + 2 * A) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hoff _)
      _ = 4 * (2 ^ (n - 1) * (D.card * R + A)) := by ring
  exact Nat.le_of_mul_le_mul_left h4 (by norm_num)

/-- **No deletions in `D`.** The additions in `D` form a matching; if all their endpoints lie in
`Z`, then `2 A_D ≤ |Z|`. -/
theorem two_mul_card_addedIn_le (hD : IsCompleteOn a D) (hG : G ⊆ cubeEdges n)
    (hsf : SquareFree G) (hR : ∀ d ∈ affineSeed a b \ G, d.1 ∉ D)
    {Z : Finset (Finset (Fin n))}
    (hZ : ∀ e ∈ addedIn a b D G, ∀ v : Finset (Fin n), v.erase e.1 = e.2 → v ∈ Z) :
    2 * (addedIn a b D G).card ≤ Z.card := by
  have hoff := sum_card_offDiag_addedAt_le (b := b) hD hsf
  have hR0 : ((affineSeed a b \ G).filter fun d => d.1 ∈ D) = ∅ := filter_eq_empty_iff.2 hR
  rw [hR0, card_empty, zero_mul, Nat.le_zero, sum_eq_zero_iff] at hoff
  have h1 : ∀ v, (addedAt a b D G v).card ≤ 1 := by
    intro v
    have h0 := hoff v (mem_univ v)
    rw [offDiag_card] at h0
    by_contra hc
    have h2c : 2 * (addedAt a b D G v).card ≤
        (addedAt a b D G v).card * (addedAt a b D G v).card :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2 : ∀ v ∉ Z, addedAt a b D G v = ∅ := fun v hv =>
    filter_eq_empty_iff.2 fun e he hve => hv (hZ e he v hve)
  calc 2 * (addedIn a b D G).card = ∑ v, (addedAt a b D G v).card := (sum_card_addedAt hG).symm
    _ = ∑ v ∈ Z, (addedAt a b D G v).card :=
        (sum_subset (subset_univ Z) fun v _ hv => by rw [h2 v hv, card_empty]).symm
    _ ≤ ∑ v ∈ Z, 1 := sum_le_sum fun v _ => h1 v
    _ = Z.card := by rw [sum_const, smul_eq_mul, mul_one]

variable {C : Fin n → Finset (Fin n)}

/-- **No deletions, one complete block.** Let the directions of `D` share the blocker set `C i₀`
of a blocker system, and let `a` induce a tournament on `C i₀`. If `S(a, b) ⊆ G`, the additions in
`D` have no blockers, so both endpoints of each lie where every `f_j`, `j ∈ C i₀`, vanishes; they
form a matching. Hence `A_D · 2^{⌊|C i₀|/2⌋} ≤ 2^{n-1}`. -/
theorem card_addedIn_mul_le_of_subset (hn : 0 < n) (hC : IsBlockerSystem a C) {i₀ : Fin n}
    (hT : InducesTournament a (C i₀)) (hD : IsCompleteOn a D) (hSG : affineSeed a b ⊆ G)
    (hG : G ⊆ cubeEdges n) (hsf : SquareFree G) (hCD : ∀ i ∈ D, C i = C i₀) :
    (addedIn a b D G).card * 2 ^ ((C i₀).card / 2) ≤ 2 ^ (n - 1) := by
  set Z := univ.filter fun v : Finset (Fin n) => ∀ j ∈ C i₀, b j + linForm (a j) v = 0 with hZ
  have hZcard : Z.card * 2 ^ ((C i₀).card / 2) ≤ 2 ^ n :=
    card_zeroSet_mul_le hC.diag hT b
  have hZmem : ∀ e ∈ addedIn a b D G, ∀ v : Finset (Fin n), v.erase e.1 = e.2 → v ∈ Z := by
    intro e he v hv
    rw [hZ, mem_filter]
    refine ⟨mem_univ _, fun j hj => ?_⟩
    have hj' : j ∈ C e.1 := by
      rw [hCD e.1 (mem_filter.1 he).2]
      exact hj
    have hb := blockers_eq_empty_of_subset hC hSG hG hsf (mem_filter.1 he).1
    have hnot : ¬ (b j + linForm (a j) e.2 = 1) := fun h =>
      eq_empty_iff_forall_notMem.1 hb j (mem_filter.2 ⟨hj', h⟩)
    rw [← hv, linForm_erase_of_eq_zero (hC.back e.1 j hj')] at hnot
    exact zmod2_eq_zero_of_ne_one hnot
  have hmatch := two_mul_card_addedIn_le hD hG hsf
    (fun d hd => absurd (hSG (mem_sdiff.1 hd).1) (mem_sdiff.1 hd).2) hZmem
  have h2n : (2 : ℕ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h2n] at hZcard
  have h3 : 2 * ((addedIn a b D G).card * 2 ^ ((C i₀).card / 2)) ≤ 2 * 2 ^ (n - 1) := by
    calc 2 * ((addedIn a b D G).card * 2 ^ ((C i₀).card / 2))
        = 2 * (addedIn a b D G).card * 2 ^ ((C i₀).card / 2) := by ring
      _ ≤ Z.card * 2 ^ ((C i₀).card / 2) := Nat.mul_le_mul_right _ hmatch
      _ ≤ 2 * 2 ^ (n - 1) := hZcard
  exact Nat.le_of_mul_le_mul_left h3 (by norm_num)

end CompleteBlocks

end MathProofs.Erdos86.Barriers
