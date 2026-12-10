import MathProofs.Erdos86.Barriers.LinearForms
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# PROOF.md Theorem 7: supersaturation for boundedly many linear forms

PROOF.md's supersaturation variant: dense directions given by boundedly many linear forms force
many full squares, whether or not the graph is square-free. `fullSquares G k l` is the set of
vertices at which the square on `k, l` is full.

* Homogeneous groups (`two_pow_le_sixteen_mul_sum`): in a homogeneous group of more than
  `2^{r+1} + 2` dense directions, the good sets `A_k` of the interior directions have at least
  `2^{n-r}` vertices each, so they overlap: `Σ_{k ≠ l} |A_k ∩ A_l| ≥ Σ_k |A_k| - 2^n ≥ 2^n`
  (`sum_card_le_card_add_sum_inter`). A vertex good for `k` and `l` gives a full square on `k, l`
  at a vertex that differs from it only in the bits `k, l, p, q`
  (`LinearForms.exists_isFullSquare_of_good`), so at most `16` good vertices give each square
  (`card_good_inter_le`). The ordered pairs of the group carry at least `2^n/16` full squares.
* `K`-subsets (`two_pow_le_sixteen_mul_sum_of_card`): with `K = superBound r`, Ramsey for ordered
  pairs finds such a group in any `K` dense directions given by `r` linear forms.
* Double counting (`mul_le_of_forall_powersetCard`) over the `K`-subsets of `m ≥ K` such
  directions gives `m (m - 1) 2^n / (16 K (K - 1))` full squares on their ordered pairs.
* Deletions (`sum_card_fullSquares_le`): each full square of `H` has an edge outside a square-free
  `G`, and each edge lies on at most `2m` ordered squares on the `m` directions. So reaching `G`
  from `H` deletes at least `(m - 1) 2^n / (32 K (K - 1))` edges (`mul_two_pow_le`). As SPECTRAL.md
  stresses, this restricted-direction count does not shrink merely because `m ≪ n`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace Supersaturation

open TransitiveExact LinearForms

variable {n r : ℕ}

/-! ### Full squares -/

/-- The square on `i, j` at `y` is the square on `j, i` at `y`. -/
theorem isFullSquare_comm {G : Finset (Fin n × Finset (Fin n))} {i j : Fin n}
    {y : Finset (Fin n)} : IsFullSquare G i j y ↔ IsFullSquare G j i y := by
  unfold IsFullSquare
  tauto

open scoped Classical in
/-- The vertices `y` avoiding bits `i, j` at which the square on `i, j` is full in `G`. -/
noncomputable def fullSquares (G : Finset (Fin n × Finset (Fin n))) (i j : Fin n) :
    Finset (Finset (Fin n)) :=
  univ.filter fun y => i ∉ y ∧ j ∉ y ∧ IsFullSquare G i j y

/-- Membership in `fullSquares`. -/
theorem mem_fullSquares {G : Finset (Fin n × Finset (Fin n))} {i j : Fin n}
    {y : Finset (Fin n)} : y ∈ fullSquares G i j ↔ i ∉ y ∧ j ∉ y ∧ IsFullSquare G i j y := by
  classical
  unfold fullSquares
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- Full squares on `i, j` are full squares on `j, i`. -/
theorem fullSquares_comm (G : Finset (Fin n × Finset (Fin n))) (i j : Fin n) :
    fullSquares G i j = fullSquares G j i := by
  ext y
  rw [mem_fullSquares, mem_fullSquares, isFullSquare_comm]
  tauto

/-- The vertices agreeing with `y` outside `T`. -/
def nbhd (T y : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  T.powerset.image fun s => (y \ T) ∪ s

/-- At most `2^{|T|}` vertices agree with `y` outside `T`. -/
theorem card_nbhd_le (T y : Finset (Fin n)) : (nbhd T y).card ≤ 2 ^ T.card :=
  card_image_le.trans (card_powerset T).le

/-- A vertex agreeing with `y` outside `T` lies in `nbhd T y`. -/
theorem mem_nbhd {T y z : Finset (Fin n)} (h : ∀ k, k ∉ T → (k ∈ y ↔ k ∈ z)) :
    z ∈ nbhd T y := by
  refine mem_image.2 ⟨z ∩ T, mem_powerset.2 inter_subset_right, ?_⟩
  ext k
  by_cases hk : k ∈ T
  · simp [hk]
  · simp [hk, h k hk]

/-! ### Homogeneous groups -/

/-- **Overlaps.** Sets `A_k ⊆ β`, `k ∈ J`, satisfy `Σ_k |A_k| ≤ |β| + Σ_{k ≠ l} |A_k ∩ A_l|`. -/
theorem sum_card_le_card_add_sum_inter {ι β : Type*} [DecidableEq ι] [Fintype β] [DecidableEq β]
    (J : Finset ι) (A : ι → Finset β) :
    ∑ k ∈ J, (A k).card ≤ Fintype.card β + ∑ kl ∈ J.offDiag, (A kl.1 ∩ A kl.2).card := by
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun k (z : β) => z ∈ A k)
    (s := J) (t := univ)
  have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (kl : ι × ι) (z : β) => z ∈ A kl.1 ∧ z ∈ A kl.2) (s := J.offDiag) (t := univ)
  have e1 : ∀ k, bipartiteAbove (fun k (z : β) => z ∈ A k) univ k = A k := fun k => by
    ext z
    simp [bipartiteAbove]
  have e2 : ∀ kl : ι × ι, bipartiteAbove (fun (kl : ι × ι) (z : β) => z ∈ A kl.1 ∧ z ∈ A kl.2)
      univ kl = A kl.1 ∩ A kl.2 := fun kl => by
    ext z
    simp [bipartiteAbove]
  have e3 : ∀ z, bipartiteBelow (fun (kl : ι × ι) (z : β) => z ∈ A kl.1 ∧ z ∈ A kl.2) J.offDiag z
      = (bipartiteBelow (fun k (z : β) => z ∈ A k) J z).offDiag := fun z => by
    ext kl
    simp only [bipartiteBelow, mem_filter, mem_offDiag]
    tauto
  simp only [e1] at h1
  simp only [e2, e3] at h2
  rw [h1, h2, ← card_univ (α := β), card_eq_sum_ones (univ : Finset β), ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [offDiag_card]
  generalize (bipartiteBelow (fun k (z : β) => z ∈ A k) J z).card = d
  rcases d with _ | m
  · simp
  · have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      rw [Nat.mul_succ, Nat.add_sub_cancel]
    rw [this]
    nlinarith

/-- The vertices `x` at which `g` holds at more than two of `L x + {0, a, b, a + b}`. -/
def goodSet (g : (Fin r → ZMod 2) → Bool) (L : Fin r → Fin n → ZMod 2) (a b : Fin r → ZMod 2) :
    Finset (Finset (Fin n)) :=
  univ.filter fun x => 2 < shiftCount g a b (state L x)

/-- Membership in `goodSet`. -/
theorem mem_goodSet {g : (Fin r → ZMod 2) → Bool} {L : Fin r → Fin n → ZMod 2}
    {a b : Fin r → ZMod 2} {x : Finset (Fin n)} :
    x ∈ goodSet g L a b ↔ 2 < shiftCount g a b (state L x) := by
  rw [goodSet, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- **Good overlaps give full squares.** For interior directions `k ≠ l` of a homogeneous group
with extremes `p, q`, at most `16 |FS(k, l)|` vertices are good for both. -/
theorem card_good_inter_le {G : Finset (Fin n × Finset (Fin n))} {k l p q : Fin n} (hkl : k ≠ l)
    (hpk : p ≠ k) (hpl : p ≠ l) (hqk : q ≠ k) (hql : q ≠ l) {Lk Ll : Fin r → Fin n → ZMod 2}
    {gk gl : (Fin r → ZMod 2) → Bool} (hk : IsRep G k Lk gk) (hl : IsRep G l Ll gl)
    {a b : Fin r → ZMod 2} (hLkl : col Lk l = a) (hLlk : col Ll k = b) (hkp : col Lk p = b)
    (hkq : col Lk q = a) (hlp : col Ll p = b) (hlq : col Ll q = a) :
    (goodSet gk Lk a b ∩ goodSet gl Ll a b).card ≤ 16 * (fullSquares G k l).card := by
  have hsub : goodSet gk Lk a b ∩ goodSet gl Ll a b ⊆
      (fullSquares G k l).biUnion (nbhd {k, l, p, q}) := by
    intro z hz
    rw [mem_inter, mem_goodSet, mem_goodSet] at hz
    obtain ⟨y, hyk, hyl, hsq, hy⟩ := exists_isFullSquare_of_good hkl hpk hpl hqk hql hk hl hLkl
      hLlk hkp hkq hlp hlq hz.1 hz.2
    refine mem_biUnion.2 ⟨y, mem_fullSquares.2 ⟨hyk, hyl, hsq⟩, mem_nbhd fun m hm => ?_⟩
    simp only [mem_insert, mem_singleton, not_or] at hm
    exact hy m hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
  have hT : ({k, l, p, q} : Finset (Fin n)).card ≤ 4 := card_le_four
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ y ∈ fullSquares G k l, (nbhd {k, l, p, q} y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ fullSquares G k l, 16 := sum_le_sum fun y _ =>
        (card_nbhd_le _ _).trans ((Nat.pow_le_pow_right (by norm_num) hT).trans (by norm_num))
    _ = 16 * (fullSquares G k l).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Homogeneous groups.** If more than `2^{r+1} + 2` dense directions given by `r` linear forms
have all their pairs `k < l` of one colour `(L_k e_l, L_l e_k) = (a, b)`, their ordered pairs
carry at least `2^n/16` full squares. -/
theorem two_pow_le_sixteen_mul_sum {G : Finset (Fin n × Finset (Fin n))}
    {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool}
    {I : Finset (Fin n)} (hrep : ∀ k ∈ I, IsRep G k (L k) (g k))
    (hdense : ∀ k ∈ I,
      2 ^ n < 2 * (univ.filter fun x : Finset (Fin n) => g k (state (L k) x) = true).card)
    {a b : Fin r → ZMod 2}
    (hhom : ∀ k ∈ I, ∀ l ∈ I, k < l → col (L k) l = a ∧ col (L l) k = b)
    (hI : 2 ^ (r + 1) + 2 < I.card) :
    2 ^ n ≤ 16 * ∑ kl ∈ I.offDiag, (fullSquares G kl.1 kl.2).card := by
  have hne : I.Nonempty := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hI)
  obtain ⟨p, hp, hpmin⟩ : ∃ p ∈ I, ∀ k ∈ I, p ≤ k :=
    ⟨I.min' hne, min'_mem I hne, fun k hk => min'_le I k hk⟩
  obtain ⟨q, hq, hqmax⟩ : ∃ q ∈ I, ∀ k ∈ I, k ≤ q :=
    ⟨I.max' hne, max'_mem I hne, fun k hk => le_max' I k hk⟩
  -- The interior directions.
  obtain ⟨J, hJdef⟩ : ∃ J, J = (I.erase p).erase q := ⟨_, rfl⟩
  have hJcard : 2 ^ (r + 1) < J.card := by
    have h1 := pred_card_le_card_erase (s := I) (a := p)
    have h2 := pred_card_le_card_erase (s := I.erase p) (a := q)
    rw [hJdef]
    omega
  have hJ : ∀ k ∈ J, k ∈ I ∧ p < k ∧ k < q := by
    intro k hk
    rw [hJdef] at hk
    have hkq := ne_of_mem_erase hk
    have hkp := ne_of_mem_erase (mem_of_mem_erase hk)
    have hkI := mem_of_mem_erase (mem_of_mem_erase hk)
    exact ⟨hkI, lt_of_le_of_ne (hpmin k hkI) (Ne.symm hkp), lt_of_le_of_ne (hqmax k hkI) hkq⟩
  -- The good sets of the interior directions have at least `2^{n+1}` vertices in total.
  have hgood : ∀ k ∈ J, 2 ^ n ≤ 2 ^ r * (goodSet (g k) (L k) a b).card := by
    intro k hk
    obtain ⟨hkI, hpk, hkq⟩ := hJ k hk
    exact two_pow_le_card_good (hhom p hp k hkI hpk).2 (hhom k hkI q hq hkq).1 (hdense k hkI)
  have hsum : 2 * 2 ^ n ≤ ∑ k ∈ J, (goodSet (g k) (L k) a b).card := by
    have hmul : 2 ^ r * (2 * 2 ^ n) ≤ 2 ^ r * ∑ k ∈ J, (goodSet (g k) (L k) a b).card := by
      calc 2 ^ r * (2 * 2 ^ n) = 2 ^ (r + 1) * 2 ^ n := by rw [pow_succ]; ring
        _ ≤ J.card * 2 ^ n := Nat.mul_le_mul_right _ hJcard.le
        _ = ∑ _k ∈ J, 2 ^ n := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ J, 2 ^ r * (goodSet (g k) (L k) a b).card := sum_le_sum hgood
        _ = 2 ^ r * ∑ k ∈ J, (goodSet (g k) (L k) a b).card := by rw [mul_sum]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hover := sum_card_le_card_add_sum_inter J fun k => goodSet (g k) (L k) a b
  rw [Fintype.card_finset, Fintype.card_fin] at hover
  -- Each overlap gives full squares.
  have hpair : ∀ kl ∈ J.offDiag, (goodSet (g kl.1) (L kl.1) a b ∩
      goodSet (g kl.2) (L kl.2) a b).card ≤ 16 * (fullSquares G kl.1 kl.2).card := by
    rintro ⟨k, l⟩ hkl
    rw [mem_offDiag] at hkl
    obtain ⟨hk, hl, hne⟩ := hkl
    obtain ⟨hkI, hpk, hkq⟩ := hJ k hk
    obtain ⟨hlI, hpl, hlq⟩ := hJ l hl
    rcases lt_or_gt_of_ne hne with h | h
    · exact card_good_inter_le hne hpk.ne hpl.ne hkq.ne' hlq.ne' (hrep k hkI) (hrep l hlI)
        (hhom k hkI l hlI h).1 (hhom k hkI l hlI h).2 (hhom p hp k hkI hpk).2
        (hhom k hkI q hq hkq).1 (hhom p hp l hlI hpl).2 (hhom l hlI q hq hlq).1
    · show (goodSet (g k) (L k) a b ∩ goodSet (g l) (L l) a b).card ≤
        16 * (fullSquares G k l).card
      rw [inter_comm, fullSquares_comm]
      exact card_good_inter_le (Ne.symm hne) hpl.ne hpk.ne hlq.ne' hkq.ne' (hrep l hlI)
        (hrep k hkI) (hhom l hlI k hkI h).1 (hhom l hlI k hkI h).2 (hhom p hp l hlI hpl).2
        (hhom l hlI q hq hlq).1 (hhom p hp k hkI hpk).2 (hhom k hkI q hq hkq).1
  have hJI : J ⊆ I := fun k hk => (hJ k hk).1
  calc 2 ^ n ≤ ∑ kl ∈ J.offDiag, (goodSet (g kl.1) (L kl.1) a b ∩
        goodSet (g kl.2) (L kl.2) a b).card := by omega
    _ ≤ ∑ kl ∈ J.offDiag, 16 * (fullSquares G kl.1 kl.2).card := sum_le_sum hpair
    _ = 16 * ∑ kl ∈ J.offDiag, (fullSquares G kl.1 kl.2).card := by rw [mul_sum]
    _ ≤ 16 * ∑ kl ∈ I.offDiag, (fullSquares G kl.1 kl.2).card :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (offDiag_mono hJI))

/-- The number `(4^r + 1)^{4^r (2^{r+1} + 2) + 1}` of dense directions, given by `r` linear forms
each, that contain a homogeneous group of more than `2^{r+1} + 2` directions. -/
def superBound (r : ℕ) : ℕ :=
  (4 ^ r + 1) ^ (4 ^ r * (2 ^ (r + 1) + 2) + 1)

/-- `superBound r ≥ 2`. -/
theorem two_le_superBound (r : ℕ) : 2 ≤ superBound r := by
  have h4 : 1 ≤ 4 ^ r := Nat.one_le_pow r 4 (by norm_num)
  calc 2 ≤ 4 ^ r + 1 := by omega
    _ ≤ superBound r := Nat.le_self_pow (by omega) _

/-- **Supersaturation for one set.** At least `superBound r` dense directions, given by `r` linear
forms each, carry at least `2^n/16` full squares on their ordered pairs. -/
theorem two_pow_le_sixteen_mul_sum_of_card {G : Finset (Fin n × Finset (Fin n))}
    (hGc : G ⊆ cubeEdges n) {S : Finset (Fin n)} (hS : S ⊆ denseDirs G)
    {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool}
    (hrep : ∀ k ∈ S, IsRep G k (L k) (g k)) (hcard : superBound r ≤ S.card) :
    2 ^ n ≤ 16 * ∑ kl ∈ S.offDiag, (fullSquares G kl.1 kl.2).card := by
  have hκ : Fintype.card ((Fin r → ZMod 2) × (Fin r → ZMod 2)) = 4 ^ r := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
    norm_num
  obtain ⟨I, hIS, hIcard, ⟨a, b⟩, hI⟩ := OrderedRamsey.exists_homogeneous
    (fun k l : Fin n => (col (L k) l, col (L l) k)) (2 ^ (r + 1) + 2) S
    (by rw [hκ]; exact hcard)
  have h := two_pow_le_sixteen_mul_sum (I := I) (fun k hk => hrep k (hIS hk)) (fun k hk => ?_)
    (fun k hk l hl hkl => Prod.ext_iff.1 (hI k hk l hl hkl)) hIcard
  · exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (offDiag_mono hIS)))
  · have hkX := (mem_filter.1 (hS (hIS hk))).2
    rw [card_filter_rep hGc (hrep k (hIS hk))]
    omega

/-! ### Double counting -/

/-- **Double counting over `K`-subsets.** If every `K`-subset `S` of `D` has
`A ≤ Σ_{k ≠ l ∈ S} f(k, l)`, then `|D| (|D| - 1) A ≤ K (K - 1) Σ_{k ≠ l ∈ D} f(k, l)`. -/
theorem mul_le_of_forall_powersetCard {ι : Type*} [DecidableEq ι] {D : Finset ι} {K : ℕ}
    (hK : 2 ≤ K) (hKD : K ≤ D.card) (f : ι × ι → ℕ) {A : ℕ}
    (hS : ∀ S ∈ D.powersetCard K, A ≤ ∑ kl ∈ S.offDiag, f kl) :
    D.card * (D.card - 1) * A ≤ K * (K - 1) * ∑ kl ∈ D.offDiag, f kl := by
  -- Each ordered pair of `D` lies in at most `C(|D| - 2, K - 2)` of the `K`-subsets.
  have hcount : ∀ kl ∈ D.offDiag,
      ((D.powersetCard K).filter fun S => kl ∈ S.offDiag).card ≤ (D.card - 2).choose (K - 2) := by
    rintro ⟨k, l⟩ hkl
    rw [mem_offDiag] at hkl
    obtain ⟨hk, hl, hne⟩ := hkl
    have hlk : l ∈ D.erase k := mem_erase.2 ⟨Ne.symm hne, hl⟩
    have hcardD : ((D.erase k).erase l).card = D.card - 2 := by
      rw [card_erase_of_mem hlk, card_erase_of_mem hk]
      omega
    rw [← hcardD, ← card_powersetCard]
    refine card_le_card_of_injOn (fun S => (S.erase k).erase l) (fun S hS => ?_)
      (fun S hS S' hS' h => ?_)
    · rw [mem_coe, mem_filter, mem_powersetCard, mem_offDiag] at hS
      obtain ⟨⟨hSD, hSK⟩, hkS, hlS, -⟩ := hS
      rw [mem_coe, mem_powersetCard]
      refine ⟨erase_subset_erase _ (erase_subset_erase _ hSD), ?_⟩
      rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, hlS⟩), card_erase_of_mem hkS, hSK]
      omega
    · rw [mem_coe, mem_filter, mem_offDiag] at hS hS'
      have e : ∀ T : Finset ι, k ∈ T → l ∈ T → T = insert k (insert l ((T.erase k).erase l)) :=
        fun T hkT hlT => by
          rw [insert_erase (mem_erase.2 ⟨Ne.symm hne, hlT⟩), insert_erase hkT]
      calc S = insert k (insert l ((S.erase k).erase l)) := e S hS.2.1 hS.2.2.1
        _ = insert k (insert l ((S'.erase k).erase l)) :=
            congrArg (fun X => insert k (insert l X)) h
        _ = S' := (e S' hS'.2.1 hS'.2.2.1).symm
  -- Swap the sums.
  have hswap : ∑ S ∈ D.powersetCard K, ∑ kl ∈ S.offDiag, f kl =
      ∑ kl ∈ D.offDiag, f kl * ((D.powersetCard K).filter fun S => kl ∈ S.offDiag).card := by
    have h1 : ∀ S ∈ D.powersetCard K, ∑ kl ∈ S.offDiag, f kl =
        ∑ kl ∈ D.offDiag, if kl ∈ S.offDiag then f kl else 0 := by
      intro S hS
      rw [sum_ite_mem, inter_eq_right.2 (offDiag_mono (mem_powersetCard.1 hS).1)]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun kl _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have hlow : D.card.choose K * A ≤ ∑ S ∈ D.powersetCard K, ∑ kl ∈ S.offDiag, f kl := by
    calc D.card.choose K * A = ∑ _S ∈ D.powersetCard K, A := by
          rw [sum_const, card_powersetCard, smul_eq_mul]
      _ ≤ _ := sum_le_sum hS
  have hup : ∑ kl ∈ D.offDiag, f kl * ((D.powersetCard K).filter fun S => kl ∈ S.offDiag).card ≤
      (∑ kl ∈ D.offDiag, f kl) * (D.card - 2).choose (K - 2) := by
    rw [sum_mul]
    exact sum_le_sum fun kl hkl => Nat.mul_le_mul_left _ (hcount kl hkl)
  -- `C(m, K) K (K - 1) = m (m - 1) C(m - 2, K - 2)`.
  have hid : D.card.choose K * (K * (K - 1)) =
      D.card * (D.card - 1) * (D.card - 2).choose (K - 2) := by
    obtain ⟨m, hm⟩ : ∃ m, D.card = m + 1 + 1 := ⟨D.card - 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, K = j + 1 + 1 := ⟨K - 2, by omega⟩
    rw [hm, hj, show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
      show j + 1 + 1 - 1 = j + 1 by omega, show j + 1 + 1 - 2 = j by omega]
    have h1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
    have h2 := Nat.add_one_mul_choose_eq m j
    calc (m + 1 + 1).choose (j + 1 + 1) * ((j + 1 + 1) * (j + 1))
        = ((m + 1 + 1).choose (j + 1 + 1) * (j + 1 + 1)) * (j + 1) := by ring
      _ = ((m + 1 + 1) * (m + 1).choose (j + 1)) * (j + 1) := by rw [← h1]
      _ = (m + 1 + 1) * ((m + 1).choose (j + 1) * (j + 1)) := by ring
      _ = (m + 1 + 1) * ((m + 1) * m.choose j) := by rw [← h2]
      _ = (m + 1 + 1) * (m + 1) * m.choose j := by ring
  have hpos : 0 < (D.card - 2).choose (K - 2) := Nat.choose_pos (by omega)
  have key : D.card * (D.card - 1) * A * (D.card - 2).choose (K - 2) ≤
      K * (K - 1) * (∑ kl ∈ D.offDiag, f kl) * (D.card - 2).choose (K - 2) := by
    calc D.card * (D.card - 1) * A * (D.card - 2).choose (K - 2)
        = A * (D.card * (D.card - 1) * (D.card - 2).choose (K - 2)) := by ring
      _ = (D.card.choose K * A) * (K * (K - 1)) := by rw [← hid]; ring
      _ ≤ ((∑ kl ∈ D.offDiag, f kl) * (D.card - 2).choose (K - 2)) * (K * (K - 1)) :=
          Nat.mul_le_mul_right _ (hlow.trans (hswap.le.trans hup))
      _ = K * (K - 1) * (∑ kl ∈ D.offDiag, f kl) * (D.card - 2).choose (K - 2) := by ring
  exact Nat.le_of_mul_le_mul_right key hpos

/-! ### Deletions -/

/-- The ordered squares `((k, l), y)` on directions in `D` through the edge `e = (k', x)`:
`((k', l), x \ {l})` and `((l, k'), x \ {l})` for `l ∈ D`. -/
def squaresThrough (D : Finset (Fin n)) (e : Fin n × Finset (Fin n)) :
    Finset ((Fin n × Fin n) × Finset (Fin n)) :=
  (D.image fun l => ((e.1, l), e.2.erase l)) ∪ (D.image fun l => ((l, e.1), e.2.erase l))

/-- An edge lies on at most `2 |D|` ordered squares on directions in `D`. -/
theorem card_squaresThrough_le (D : Finset (Fin n)) (e : Fin n × Finset (Fin n)) :
    (squaresThrough D e).card ≤ 2 * D.card := by
  unfold squaresThrough
  calc _ ≤ _ := card_union_le _ _
    _ ≤ D.card + D.card := add_le_add card_image_le card_image_le
    _ = 2 * D.card := by ring

/-- **Deletions.** If `G` is square-free, each full square of `H` has an edge of `H \ G`. An edge
lies on at most `2 |D|` ordered squares on directions in `D`, so the ordered pairs of `D` carry at
most `2 |D| |H \ G|` full squares of `H`. -/
theorem sum_card_fullSquares_le {G H : Finset (Fin n × Finset (Fin n))} (hsf : SquareFree G)
    (D : Finset (Fin n)) :
    ∑ kl ∈ D.offDiag, (fullSquares H kl.1 kl.2).card ≤ 2 * D.card * (H \ G).card := by
  classical
  have hsigma : ∑ kl ∈ D.offDiag, (fullSquares H kl.1 kl.2).card =
      ((D.offDiag ×ˢ univ).filter fun t : (Fin n × Fin n) × Finset (Fin n) =>
        t.2 ∈ fullSquares H t.1.1 t.1.2).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun kl _ => ?_
    rw [← card_filter]
    congr 1
    ext y
    simp
  rw [hsigma]
  have hsub : ((D.offDiag ×ˢ univ).filter fun t : (Fin n × Fin n) × Finset (Fin n) =>
      t.2 ∈ fullSquares H t.1.1 t.1.2) ⊆ (H \ G).biUnion (squaresThrough D) := by
    rintro ⟨⟨k, l⟩, y⟩ ht
    rw [mem_filter, mem_product, mem_offDiag, mem_fullSquares] at ht
    obtain ⟨⟨⟨hkD, hlD, hkl⟩, -⟩, hky, hly, h1, h2, h3, h4⟩ := ht
    have hG := hsf k l y hkl hky hly
    rw [mem_biUnion]
    by_cases g1 : (k, y) ∈ G
    · by_cases g2 : (l, y) ∈ G
      · by_cases g3 : (l, insert k y) ∈ G
        · have g4 : (k, insert l y) ∉ G := fun g4 => hG ⟨g1, g2, g3, g4⟩
          exact ⟨(k, insert l y), mem_sdiff.2 ⟨h4, g4⟩, mem_union_left _
            (mem_image.2 ⟨l, hlD, Prod.ext rfl (erase_insert hly)⟩)⟩
        · exact ⟨(l, insert k y), mem_sdiff.2 ⟨h3, g3⟩, mem_union_right _
            (mem_image.2 ⟨k, hkD, Prod.ext rfl (erase_insert hky)⟩)⟩
      · exact ⟨(l, y), mem_sdiff.2 ⟨h2, g2⟩, mem_union_right _
          (mem_image.2 ⟨k, hkD, Prod.ext rfl (erase_eq_of_notMem hky)⟩)⟩
    · exact ⟨(k, y), mem_sdiff.2 ⟨h1, g1⟩, mem_union_left _
        (mem_image.2 ⟨l, hlD, Prod.ext rfl (erase_eq_of_notMem hly)⟩)⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ e ∈ H \ G, (squaresThrough D e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ H \ G, 2 * D.card := sum_le_sum fun e _ => card_squaresThrough_le D e
    _ = 2 * D.card * (H \ G).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Supersaturation.** Let `m ≥ K = superBound r` dense directions of `H ⊆ Q_n` be given by `r`
linear forms each. Then reaching a square-free `G` deletes many edges of `H`:
`m (m - 1) 2^n ≤ 32 m K (K - 1) |H \ G|`. -/
theorem mul_two_pow_le {G H : Finset (Fin n × Finset (Fin n))} (hHc : H ⊆ cubeEdges n)
    (hsf : SquareFree G) {D : Finset (Fin n)} (hD : D ⊆ denseDirs H)
    {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool}
    (hrep : ∀ k ∈ D, IsRep H k (L k) (g k)) (hcard : superBound r ≤ D.card) :
    D.card * (D.card - 1) * 2 ^ n ≤
      superBound r * (superBound r - 1) * (32 * D.card * (H \ G).card) := by
  have h := mul_le_of_forall_powersetCard (two_le_superBound r) hcard
    (fun kl => 16 * (fullSquares H kl.1 kl.2).card) (A := 2 ^ n) fun S hS => by
      rw [mem_powersetCard] at hS
      rw [← mul_sum]
      exact two_pow_le_sixteen_mul_sum_of_card hHc (hS.1.trans hD) (fun k hk => hrep k (hS.1 hk))
        hS.2.ge
  rw [← mul_sum] at h
  have hdel := sum_card_fullSquares_le (H := H) hsf D
  calc D.card * (D.card - 1) * 2 ^ n
      ≤ superBound r * (superBound r - 1) *
          (16 * ∑ kl ∈ D.offDiag, (fullSquares H kl.1 kl.2).card) := h
    _ ≤ superBound r * (superBound r - 1) * (16 * (2 * D.card * (H \ G).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdel)
    _ = superBound r * (superBound r - 1) * (32 * D.card * (H \ G).card) := by ring

end Supersaturation

end MathProofs.Erdos86.Barriers
