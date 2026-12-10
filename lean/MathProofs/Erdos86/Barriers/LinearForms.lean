import MathProofs.Erdos86.Barriers.OrderedRamsey
import MathProofs.Erdos86.Barriers.TransitiveExact

/-!
# PROOF.md Theorem 7: directions given by boundedly many linear forms

`linearForms_barrier : Theorem7_linearForms` and `linearForms_constantGrowth :
Theorem7_constantGrowth` prove the `Statements.lean` propositions as stated there. Let `G ⊆ Q_n` be
square-free, with every direction retaining its edges by a Boolean function of at most `r` linear
forms of the vertex bits. Call direction `i` dense if it retains more than half its edges. Fewer
than `D_r = (4^r + 1)^{4^r (2^r + 2) + 1}` (`denseBound`) directions are dense (`card_dense_lt`),
so `ρ(G) ≤ 1/2 + D_r/n`, and `D_r ≤ 2^{9 r 2^{4r}}` for `r ≥ 1`. The count holds for any set of
dense directions with normal forms (`card_lt_of_isRep`); `QuadraticBarrier` uses this.

* Normal form (`exists_isRep`): pad to exactly `r` forms `L_i` and zero their column `i`. Then
  the edge `(i, x)` is retained iff `g_i(L_i x)` for a Boolean function `g_i` on `F₂^r`, and the
  state `L_i x` does not depend on bit `i`.
* Colours: colour each pair `k < l` of dense directions by the columns `(L_k e_l, L_l e_k)`, with
  `4^r` colours. Ramsey for ordered pairs (`OrderedRamsey.exists_homogeneous`) gives more than
  `2^r + 2` dense directions with one colour `(a, b)`.
* No large homogeneous group (`card_le_of_homogeneous`). Let `p < q` be its extremes. For an
  interior direction `k`, flipping bits `p` and `q` shifts `L_k x` by `b` and `a`. Call `x` good
  for `k` if `g_k` holds at more than two of `L_k x + {0, a, b, a + b}` (`shiftCount`). Averaging
  over the four shifts, a dense direction has a good vertex. Translating it by the kernel of `L_k`
  gives at least `2^{n-r}` good vertices (`two_pow_le_card_good`). With more than `2^r` interior
  directions, some vertex is good for two of them, `i < j`. Clear its bits `i, j` and set bits
  `p, q` to suit: the square on `i, j` at the resulting vertex is full (`false_of_good`).

PROOF.md asks for a homogeneous group of size `2^{2s} + 3`, one Boolean function across the group,
and two interior directions on a common dense coset. The flips of `p` and `q` shift both states at
once, which is all the argument above uses. So `2^r + 3` directions, each with its own Boolean
function, and any two good interior directions suffice.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace LinearForms

open TransitiveExact

variable {n r : ℕ}

/-! ### States of vertices -/

/-- The state of the vertex `x` under the linear forms `L`: the vector of their values. -/
def state (L : Fin r → Fin n → ZMod 2) (x : Finset (Fin n)) : Fin r → ZMod 2 :=
  fun t => linForm (L t) x

/-- Column `k` of the linear forms `L`: the change of state when bit `k` flips. -/
def col (L : Fin r → Fin n → ZMod 2) (k : Fin n) : Fin r → ZMod 2 :=
  fun t => L t k

/-- In `F₂^r`, `v + v = 0`. -/
theorem add_self_zero (v : Fin r → ZMod 2) : v + v = 0 := by
  funext t
  rw [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (v t) with h | h <;> rw [h] <;> decide

/-- In `F₂^r`, adding `c` twice changes nothing. -/
theorem add_add_self (w c : Fin r → ZMod 2) : w + c + c = w := by
  rw [add_assoc, add_self_zero, add_zero]

/-- The empty vertex has state `0`. -/
theorem state_empty (L : Fin r → Fin n → ZMod 2) : state L ∅ = 0 := by
  funext t
  simp [state, linForm]

/-- Flipping bit `k` adds column `k` to the state. -/
theorem state_flip (L : Fin r → Fin n → ZMod 2) (k : Fin n) (x : Finset (Fin n)) :
    state L (flipCoord k x) = state L x + col L k :=
  funext fun t => linForm_flip (L t) k x

/-- Adding a new bit `k` adds column `k` to the state. -/
theorem state_insert (L : Fin r → Fin n → ZMod 2) {k : Fin n} {x : Finset (Fin n)} (hk : k ∉ x) :
    state L (insert k x) = state L x + col L k :=
  funext fun t => linForm_insert (L t) hk

/-- Removing bit `k` adds column `k` to the state if `k` was present. -/
theorem state_erase (L : Fin r → Fin n → ZMod 2) (k : Fin n) (x : Finset (Fin n)) :
    state L (x.erase k) = state L x + if k ∈ x then col L k else 0 := by
  split_ifs with hx
  · have h := state_insert L (notMem_erase k x)
    rw [insert_erase hx] at h
    rw [h, add_add_self]
  · rw [erase_eq_of_notMem hx, add_zero]

/-- A bit with zero column does not affect the state. -/
theorem state_erase_of_col_zero {L : Fin r → Fin n → ZMod 2} {k : Fin n} (hk : col L k = 0)
    (x : Finset (Fin n)) : state L (x.erase k) = state L x := by
  rw [state_erase, hk, ite_self, add_zero]

/-- Symmetric difference with a set gaining a new bit `k` flips bit `k`. -/
theorem symmDiff_insert {k : Fin n} {y : Finset (Fin n)} (hk : k ∉ y) (x : Finset (Fin n)) :
    symmDiff x (insert k y) = flipCoord k (symmDiff x y) := by
  ext a
  by_cases hak : a = k
  · subst hak
    by_cases hx : a ∈ x <;> simp [mem_flip, mem_symmDiff, hx, hk]
  · by_cases hx : a ∈ x <;> by_cases hy : a ∈ y <;>
      simp [mem_flip, mem_symmDiff, hx, hy, hak]

/-- The state is additive over symmetric differences. -/
theorem state_symmDiff (L : Fin r → Fin n → ZMod 2) (x y : Finset (Fin n)) :
    state L (symmDiff x y) = state L x + state L y := by
  refine Finset.induction_on y ?_ ?_
  · have h0 : symmDiff x (∅ : Finset (Fin n)) = x := by
      ext a
      simp [mem_symmDiff]
    rw [h0, state_empty, add_zero]
  · intro k y hk ih
    rw [symmDiff_insert hk, state_flip, ih, state_insert L hk, add_assoc]

/-- A bit `a ≠ c` absent from `u` stays absent after flipping bit `c`. -/
theorem notMem_flip {a c : Fin n} {u : Finset (Fin n)} (hac : a ≠ c) (ha : a ∉ u) :
    a ∉ flipCoord c u :=
  fun h => ha ((mem_flip_of_ne hac u).1 h)

/-- Flipping bit `k` does not change the vertex with bit `k` cleared. -/
theorem erase_flipCoord (k : Fin n) (x : Finset (Fin n)) : (flipCoord k x).erase k = x.erase k := by
  ext j
  by_cases hj : j = k
  · simp [hj]
  · simp [mem_erase, hj, mem_flip_of_ne hj]

/-! ### Normal form -/

/-- Direction `i` of `G` retains the edge `(i, x)` iff `g(L x)`, and `L` has zero column `i`. -/
def IsRep (G : Finset (Fin n × Finset (Fin n))) (i : Fin n) (L : Fin r → Fin n → ZMod 2)
    (g : (Fin r → ZMod 2) → Bool) : Prop :=
  col L i = 0 ∧ ∀ x, i ∉ x → ((i, x) ∈ G ↔ g (state L x) = true)

/-- **Normal form.** A direction given by at most `r` linear forms is given by exactly `r` forms
with zero column `i`, and a Boolean function. -/
theorem exists_isRep {G : Finset (Fin n × Finset (Fin n))} {i : Fin n}
    (h : DirFunOfLinearForms G r i) :
    ∃ (L : Fin r → Fin n → ZMod 2) (g : (Fin r → ZMod 2) → Bool), IsRep G i L g := by
  classical
  obtain ⟨s, hs, L, g, hg⟩ := h
  refine ⟨fun t k => if ht : (t : ℕ) < s then (if k = i then 0 else L ⟨t, ht⟩ k) else 0,
    fun v => decide (g fun u : Fin s => v ⟨u, lt_of_lt_of_le u.2 hs⟩), ?_, fun x hx => ?_⟩
  · funext t
    simp [col]
  · rw [hg x hx]
    simp only [decide_eq_true_iff]
    refine Iff.of_eq (congrArg g (funext fun u => ?_))
    simp only [state, linForm]
    refine sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := fun h => hx (h ▸ hk)
    simp [hki]

/-- For a property invariant under flipping bit `k`, half the vertices with it avoid bit `k`. -/
theorem card_filter_eq_two_mul_of_flip {k : Fin n} (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hP : ∀ x, P (flipCoord k x) ↔ P x) :
    (univ.filter P).card = 2 * (univ.filter fun x : Finset (Fin n) => k ∉ x ∧ P x).card := by
  have hC : (univ.filter fun x : Finset (Fin n) => k ∈ x ∧ P x).card =
      (univ.filter fun x : Finset (Fin n) => k ∉ x ∧ P x).card := by
    refine card_nbij' (flipCoord k) (flipCoord k) (fun x hx => ?_) (fun x hx => ?_)
      (fun x _ => flip_flip k x) (fun x _ => flip_flip k x)
    · rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_univ _, fun h => (mem_flip_self k x).1 h hx.2.1, (hP x).2 hx.2.2⟩
    · rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_univ _, (mem_flip_self k x).2 hx.2.1, (hP x).2 hx.2.2⟩
  have hsplit : univ.filter P = (univ.filter fun x : Finset (Fin n) => k ∉ x ∧ P x) ∪
      (univ.filter fun x : Finset (Fin n) => k ∈ x ∧ P x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    tauto
  have hdisj : Disjoint (univ.filter fun x : Finset (Fin n) => k ∉ x ∧ P x)
      (univ.filter fun x : Finset (Fin n) => k ∈ x ∧ P x) := by
    rw [disjoint_filter]
    exact fun x _ h1 h2 => h1.1 h2.1
  rw [hsplit, card_union_of_disjoint hdisj, hC, two_mul]

/-- With zero column `k`, half the vertices where `g(L x)` holds avoid bit `k`. -/
theorem card_filter_eq_two_mul {L : Fin r → Fin n → ZMod 2} {k : Fin n} (hk : col L k = 0)
    (g : (Fin r → ZMod 2) → Bool) :
    (univ.filter fun x : Finset (Fin n) => g (state L x) = true).card =
      2 * (univ.filter fun x : Finset (Fin n) => k ∉ x ∧ g (state L x) = true).card :=
  card_filter_eq_two_mul_of_flip _ fun x => by rw [state_flip, hk, add_zero]

/-- In a subgraph of `Q_n`, a direction with a normal form retains its edges at half the vertices
where `g(L x)` holds. -/
theorem card_filter_rep {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n) {k : Fin n}
    {L : Fin r → Fin n → ZMod 2} {g : (Fin r → ZMod 2) → Bool} (h : IsRep G k L g) :
    (univ.filter fun x : Finset (Fin n) => g (state L x) = true).card =
      2 * (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card := by
  rw [card_filter_eq_two_mul h.1 g]
  congr 2
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hx, hg⟩
    exact (h.2 x hx).2 hg
  · intro hx
    have hkx : k ∉ x := mem_cubeEdges.1 (hGc hx)
    exact ⟨hkx, (h.2 x hkx).1 hx⟩

/-! ### Kernels and good vertices -/

/-- **Kernels.** At least `2^{n-r}` vertices have state `0`. -/
theorem two_pow_le_card_ker (L : Fin r → Fin n → ZMod 2) :
    2 ^ n ≤ 2 ^ r * (univ.filter fun w : Finset (Fin n) => state L w = 0).card := by
  have hfib : ∀ v : Fin r → ZMod 2,
      (univ.filter fun x : Finset (Fin n) => state L x = v).card ≤
        (univ.filter fun w : Finset (Fin n) => state L w = 0).card := by
    intro v
    rcases (univ.filter fun x : Finset (Fin n) => state L x = v).eq_empty_or_nonempty with
      h | ⟨x0, hx0⟩
    · rw [h, card_empty]
      exact Nat.zero_le _
    · refine card_le_card_of_injOn (fun x => symmDiff x x0) (fun x hx => ?_)
        fun x _ y _ h => symmDiff_left_injective x0 h
      have hx0' := (mem_filter.1 hx0).2
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      rw [state_symmDiff, hx, hx0', add_self_zero]
  calc 2 ^ n = (univ : Finset (Finset (Fin n))).card := by
        rw [card_univ, Fintype.card_finset, Fintype.card_fin]
    _ = ∑ v : Fin r → ZMod 2, (univ.filter fun x : Finset (Fin n) => state L x = v).card :=
        card_eq_sum_card_fiberwise fun x _ => mem_univ _
    _ ≤ ∑ _v : Fin r → ZMod 2, (univ.filter fun w : Finset (Fin n) => state L w = 0).card :=
        sum_le_sum fun v _ => hfib v
    _ = 2 ^ r * (univ.filter fun w : Finset (Fin n) => state L w = 0).card := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, smul_eq_mul]

/-- The number of the four shifts `w, w + a, w + b, w + b + a` at which `g` holds. -/
def shiftCount (g : (Fin r → ZMod 2) → Bool) (a b w : Fin r → ZMod 2) : ℕ :=
  (g w).toNat + (g (w + a)).toNat + (g (w + b)).toNat + (g (w + b + a)).toNat

/-- At most four shifts. -/
theorem shiftCount_le (g : (Fin r → ZMod 2) → Bool) (a b w : Fin r → ZMod 2) :
    shiftCount g a b w ≤ 4 := by
  unfold shiftCount
  have h : ∀ c : Bool, c.toNat ≤ 1 := fun c => by cases c <;> decide
  have h1 := h (g w)
  have h2 := h (g (w + a))
  have h3 := h (g (w + b))
  have h4 := h (g (w + b + a))
  omega

/-- Shifting by `a` permutes the four shifts. -/
theorem shiftCount_add_left (g : (Fin r → ZMod 2) → Bool) (a b w : Fin r → ZMod 2) :
    shiftCount g a b (w + a) = shiftCount g a b w := by
  unfold shiftCount
  rw [add_add_self, add_right_comm w a b, add_add_self]
  ring

/-- Shifting by `b` permutes the four shifts. -/
theorem shiftCount_add_right (g : (Fin r → ZMod 2) → Bool) (a b w : Fin r → ZMod 2) :
    shiftCount g a b (w + b) = shiftCount g a b w := by
  unfold shiftCount
  rw [add_add_self]
  ring

/-- `Σ_x [g(L x)]` counts the vertices where `g(L x)` holds. -/
theorem sum_toNat (L : Fin r → Fin n → ZMod 2) (g : (Fin r → ZMod 2) → Bool) :
    ∑ x : Finset (Fin n), (g (state L x)).toNat =
      (univ.filter fun x : Finset (Fin n) => g (state L x) = true).card := by
  rw [card_filter]
  refine sum_congr rfl fun x _ => ?_
  cases g (state L x) <;> simp

/-- A function on `s` bounded by `4`, and by `2` off `P`, sums to at most `2|s| + 2|P ∩ s|`. -/
theorem sum_le_of_le_four {α : Type*} (s : Finset α) (f : α → ℕ) (P : α → Prop)
    [DecidablePred P] (h4 : ∀ x ∈ s, f x ≤ 4) (h2 : ∀ x ∈ s, ¬ P x → f x ≤ 2) :
    ∑ x ∈ s, f x ≤ 2 * s.card + 2 * (s.filter P).card := by
  calc ∑ x ∈ s, f x ≤ ∑ x ∈ s, (2 + 2 * if P x then 1 else 0) := sum_le_sum fun x hx => by
        have := h4 x hx
        split_ifs with hP
        · omega
        · have := h2 x hx hP
          omega
    _ = 2 * s.card + 2 * (s.filter P).card := by
        rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sum_boole, Nat.cast_id]
        ring

/-- **Good vertices.** Let the columns of `L` at bits `p` and `q` be `b` and `a`, and let `g` hold
at more than half of the states `L x`. Then at least `2^{n-r}` vertices are good: `g` holds at more
than two of `L x + {0, a, b, a + b}`. -/
theorem two_pow_le_card_good {L : Fin r → Fin n → ZMod 2} {g : (Fin r → ZMod 2) → Bool}
    {a b : Fin r → ZMod 2} {p q : Fin n} (hp : col L p = b) (hq : col L q = a)
    (hdense : 2 ^ n < 2 * (univ.filter fun x : Finset (Fin n) => g (state L x) = true).card) :
    2 ^ n ≤ 2 ^ r *
      (univ.filter fun x : Finset (Fin n) => 2 < shiftCount g a b (state L x)).card := by
  have hflip : ∀ (c d : Fin r → ZMod 2) (k : Fin n), col L k = c →
      ∑ x : Finset (Fin n), (g (state L x + d + c)).toNat =
        ∑ x : Finset (Fin n), (g (state L x + d)).toNat := by
    intro c d k hk
    refine Fintype.sum_equiv ⟨flipCoord k, flipCoord k, flip_flip k, flip_flip k⟩ _ _
      fun x => ?_
    show (g (state L x + d + c)).toNat = (g (state L (flipCoord k x) + d)).toNat
    rw [state_flip, hk, add_right_comm]
  have h1 := sum_toNat L g
  have h2 := hflip a 0 q hq
  have h3 := hflip b 0 p hp
  have h4 := hflip a b q hq
  simp only [add_zero] at h2 h3
  have hsum : ∑ x : Finset (Fin n), shiftCount g a b (state L x) =
      4 * (univ.filter fun x : Finset (Fin n) => g (state L x) = true).card := by
    simp only [shiftCount, sum_add_distrib]
    rw [h4, h3, h2, h1]
    ring
  have hupper : ∑ x : Finset (Fin n), shiftCount g a b (state L x) ≤
      2 * (univ : Finset (Finset (Fin n))).card +
        2 * (univ.filter fun x : Finset (Fin n) => 2 < shiftCount g a b (state L x)).card :=
    sum_le_of_le_four _ _ _ (fun x _ => shiftCount_le g a b _) fun x _ h => not_lt.mp h
  rw [hsum, card_univ, Fintype.card_finset, Fintype.card_fin] at hupper
  obtain ⟨x0, hx0⟩ :
      (univ.filter fun x : Finset (Fin n) => 2 < shiftCount g a b (state L x)).Nonempty := by
    rw [← card_pos]
    omega
  have hKD : (univ.filter fun w : Finset (Fin n) => state L w = 0).card ≤
      (univ.filter fun x : Finset (Fin n) => 2 < shiftCount g a b (state L x)).card := by
    refine card_le_card_of_injOn (fun w => symmDiff x0 w) (fun w hw => ?_)
      fun w _ w' _ h => symmDiff_right_injective x0 h
    have hx0' := (mem_filter.1 hx0).2
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
    rw [state_symmDiff, hw, add_zero]
    exact hx0'
  exact (two_pow_le_card_ker L).trans (Nat.mul_le_mul_left _ hKD)

/-! ### Full squares -/

/-- `g` holds at both ends of the pair `{w, w + c}`. -/
def PairOK (g : (Fin r → ZMod 2) → Bool) (c w : Fin r → ZMod 2) : Prop :=
  g w = true ∧ g (w + c) = true

/-- The pair `{w, w + c}` is the pair `{w + c, w}`. -/
theorem pairOK_add_self {g : (Fin r → ZMod 2) → Bool} {c w : Fin r → ZMod 2} :
    PairOK g c (w + c) ↔ PairOK g c w := by
  unfold PairOK
  rw [add_add_self]
  exact and_comm

/-- If `g` holds at more than two of the four shifts of `w`, it holds on a pair of shifts in each
direction. -/
theorem pairOK_of_two_lt {g : (Fin r → ZMod 2) → Bool} {a b w : Fin r → ZMod 2}
    (h : 2 < shiftCount g a b w) :
    (PairOK g a w ∨ PairOK g a (w + b)) ∧ (PairOK g b w ∨ PairOK g b (w + a)) := by
  unfold shiftCount at h
  unfold PairOK
  rw [add_right_comm w a b]
  revert h
  generalize g w = c1
  generalize g (w + a) = c2
  generalize g (w + b) = c3
  generalize g (w + b + a) = c4
  revert c1 c2 c3 c4
  decide

/-- **Full squares.** If `g_i` holds on the pair `{L_i y, L_i y + L_i e_j}` and `g_j` on the pair
`{L_j y, L_j y + L_j e_i}`, the square on `i, j` at `y` is full. -/
theorem isFullSquare_of_pairOK {G : Finset (Fin n × Finset (Fin n))} {i j : Fin n}
    {Li Lj : Fin r → Fin n → ZMod 2} {gi gj : (Fin r → ZMod 2) → Bool} (hi : IsRep G i Li gi)
    (hj : IsRep G j Lj gj) (hij : i ≠ j) {y : Finset (Fin n)} (hyi : i ∉ y) (hyj : j ∉ y)
    (h1 : PairOK gi (col Li j) (state Li y)) (h2 : PairOK gj (col Lj i) (state Lj y)) :
    IsFullSquare G i j y := by
  have hj' : j ∉ insert i y := fun h => (mem_insert.1 h).elim (fun h => hij h.symm) hyj
  have hi' : i ∉ insert j y := fun h => (mem_insert.1 h).elim hij hyi
  refine ⟨(hi.2 y hyi).2 h1.1, (hj.2 y hyj).2 h2.1, ?_, ?_⟩
  · rw [hj.2 _ hj', state_insert Lj hyi]
    exact h2.2
  · rw [hi.2 _ hi', state_insert Li hyj]
    exact h1.2

/-- **Good vertices give full squares**, for a vertex `y` avoiding the two directions: the square
on `i, j` is full at `y` with some of the bits `p, q` flipped. -/
theorem exists_isFullSquare_of_good_of_notMem {G : Finset (Fin n × Finset (Fin n))}
    {i j p q : Fin n} (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    {Li Lj : Fin r → Fin n → ZMod 2} {gi gj : (Fin r → ZMod 2) → Bool} (hi : IsRep G i Li gi)
    (hj : IsRep G j Lj gj) {a b : Fin r → ZMod 2} (hLij : col Li j = a) (hLji : col Lj i = b)
    (hip : col Li p = b) (hiq : col Li q = a) (hjp : col Lj p = b) (hjq : col Lj q = a)
    {y : Finset (Fin n)} (hyi : i ∉ y) (hyj : j ∉ y)
    (hgi : 2 < shiftCount gi a b (state Li y)) (hgj : 2 < shiftCount gj a b (state Lj y)) :
    ∃ y', i ∉ y' ∧ j ∉ y' ∧ IsFullSquare G i j y' ∧ ∀ k, k ≠ p → k ≠ q → (k ∈ y' ↔ k ∈ y) := by
  have hsq : ∀ y', i ∉ y' → j ∉ y' → PairOK gi a (state Li y') → PairOK gj b (state Lj y') →
      IsFullSquare G i j y' := fun y' h1 h2 h3 h4 =>
    isFullSquare_of_pairOK hi hj hij h1 h2 (hLij ▸ h3) (hLji ▸ h4)
  have hqi' := notMem_flip hqi.symm hyi
  have hqj' := notMem_flip hqj.symm hyj
  have hpi' := notMem_flip hpi.symm hyi
  have hpj' := notMem_flip hpj.symm hyj
  have hpqi := notMem_flip hpi.symm hqi'
  have hpqj := notMem_flip hpj.symm hqj'
  obtain ⟨hi1, -⟩ := pairOK_of_two_lt hgi
  obtain ⟨-, hj2⟩ := pairOK_of_two_lt hgj
  rcases hi1 with hi1 | hi1 <;> rcases hj2 with hj2 | hj2
  · exact ⟨y, hyi, hyj, hsq y hyi hyj hi1 hj2, fun k _ _ => Iff.rfl⟩
  · refine ⟨flipCoord q y, hqi', hqj', hsq _ hqi' hqj' ?_ ?_,
      fun k _ hkq => mem_flip_of_ne hkq y⟩
    · rw [state_flip, hiq, pairOK_add_self]
      exact hi1
    · rw [state_flip, hjq]
      exact hj2
  · refine ⟨flipCoord p y, hpi', hpj', hsq _ hpi' hpj' ?_ ?_,
      fun k hkp _ => mem_flip_of_ne hkp y⟩
    · rw [state_flip, hip]
      exact hi1
    · rw [state_flip, hjp, pairOK_add_self]
      exact hj2
  · refine ⟨flipCoord p (flipCoord q y), hpqi, hpqj, hsq _ hpqi hpqj ?_ ?_,
      fun k hkp hkq => ?_⟩
    · rw [state_flip, state_flip, hiq, hip, add_right_comm, pairOK_add_self]
      exact hi1
    · rw [state_flip, state_flip, hjq, hjp, pairOK_add_self]
      exact hj2
    · rw [mem_flip_of_ne hkp, mem_flip_of_ne hkq]

/-- **Good vertices give full squares.** If `z` is good for two interior directions `i, j` of a
homogeneous group with extremes `p, q`, the square on `i, j` is full at a vertex that agrees with
`z` outside the bits `i, j, p, q`. -/
theorem exists_isFullSquare_of_good {G : Finset (Fin n × Finset (Fin n))}
    {i j p q : Fin n} (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    {Li Lj : Fin r → Fin n → ZMod 2} {gi gj : (Fin r → ZMod 2) → Bool} (hi : IsRep G i Li gi)
    (hj : IsRep G j Lj gj) {a b : Fin r → ZMod 2} (hLij : col Li j = a) (hLji : col Lj i = b)
    (hip : col Li p = b) (hiq : col Li q = a) (hjp : col Lj p = b) (hjq : col Lj q = a)
    {z : Finset (Fin n)} (hzi : 2 < shiftCount gi a b (state Li z))
    (hzj : 2 < shiftCount gj a b (state Lj z)) :
    ∃ y, i ∉ y ∧ j ∉ y ∧ IsFullSquare G i j y ∧
      ∀ k, k ≠ i → k ≠ j → k ≠ p → k ≠ q → (k ∈ y ↔ k ∈ z) := by
  have h1 : 2 < shiftCount gi a b (state Li ((z.erase i).erase j)) := by
    rw [state_erase, state_erase_of_col_zero hi.1, hLij]
    split_ifs
    · rwa [shiftCount_add_left]
    · rwa [add_zero]
  have h2 : 2 < shiftCount gj a b (state Lj ((z.erase i).erase j)) := by
    rw [state_erase_of_col_zero hj.1, state_erase, hLji]
    split_ifs
    · rwa [shiftCount_add_right]
    · rwa [add_zero]
  obtain ⟨y, hyi, hyj, hsq, hy⟩ := exists_isFullSquare_of_good_of_notMem hij hpi hpj hqi hqj hi hj
    hLij hLji hip hiq hjp hjq (fun h => notMem_erase i z (mem_of_mem_erase h)) (notMem_erase j _)
    h1 h2
  refine ⟨y, hyi, hyj, hsq, fun k hki hkj hkp hkq => ?_⟩
  rw [hy k hkp hkq, mem_erase, mem_erase]
  exact ⟨fun h => h.2.2, fun h => ⟨hkj, hki, h⟩⟩

/-- **Good vertices give full squares.** No vertex is good for two interior directions `i, j` of a
homogeneous group with extremes `p, q`. -/
theorem false_of_good {G : Finset (Fin n × Finset (Fin n))} (hsf : SquareFree G)
    {i j p q : Fin n} (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j) (hqi : q ≠ i) (hqj : q ≠ j)
    {Li Lj : Fin r → Fin n → ZMod 2} {gi gj : (Fin r → ZMod 2) → Bool} (hi : IsRep G i Li gi)
    (hj : IsRep G j Lj gj) {a b : Fin r → ZMod 2} (hLij : col Li j = a) (hLji : col Lj i = b)
    (hip : col Li p = b) (hiq : col Li q = a) (hjp : col Lj p = b) (hjq : col Lj q = a)
    {z : Finset (Fin n)} (hzi : 2 < shiftCount gi a b (state Li z))
    (hzj : 2 < shiftCount gj a b (state Lj z)) : False := by
  obtain ⟨y, hyi, hyj, hsq, -⟩ := exists_isFullSquare_of_good hij hpi hpj hqi hqj hi hj hLij hLji
    hip hiq hjp hjq hzi hzj
  exact hsf i j y hij hyi hyj hsq

/-! ### Counting dense directions -/

/-- **No large homogeneous group.** At most `2^r + 2` dense directions have all their pairs
`k < l` of one colour `(L_k e_l, L_l e_k) = (a, b)`. -/
theorem card_le_of_homogeneous {G : Finset (Fin n × Finset (Fin n))} (hsf : SquareFree G)
    {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool}
    {I : Finset (Fin n)} (hrep : ∀ k ∈ I, IsRep G k (L k) (g k))
    (hdense : ∀ k ∈ I,
      2 ^ n < 2 * (univ.filter fun x : Finset (Fin n) => g k (state (L k) x) = true).card)
    {a b : Fin r → ZMod 2}
    (hhom : ∀ k ∈ I, ∀ l ∈ I, k < l → col (L k) l = a ∧ col (L l) k = b) :
    I.card ≤ 2 ^ r + 2 := by
  by_contra hI
  have hI : 2 ^ r + 2 < I.card := not_le.mp hI
  have hne : I.Nonempty := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hI)
  obtain ⟨p, hp, hpmin⟩ : ∃ p ∈ I, ∀ k ∈ I, p ≤ k :=
    ⟨I.min' hne, min'_mem I hne, fun k hk => min'_le I k hk⟩
  obtain ⟨q, hq, hqmax⟩ : ∃ q ∈ I, ∀ k ∈ I, k ≤ q :=
    ⟨I.max' hne, max'_mem I hne, fun k hk => le_max' I k hk⟩
  -- The interior directions.
  have hJcard : 2 ^ r < ((I.erase p).erase q).card := by
    have h1 := pred_card_le_card_erase (s := I) (a := p)
    have h2 := pred_card_le_card_erase (s := I.erase p) (a := q)
    omega
  have hJ : ∀ k ∈ (I.erase p).erase q, k ∈ I ∧ p < k ∧ k < q := by
    intro k hk
    have hkq := ne_of_mem_erase hk
    have hkp := ne_of_mem_erase (mem_of_mem_erase hk)
    have hkI := mem_of_mem_erase (mem_of_mem_erase hk)
    exact ⟨hkI, lt_of_le_of_ne (hpmin k hkI) (Ne.symm hkp), lt_of_le_of_ne (hqmax k hkI) hkq⟩
  -- Good vertices of the interior directions.
  set D : Fin n → Finset (Finset (Fin n)) := fun k =>
    univ.filter fun x : Finset (Fin n) => 2 < shiftCount (g k) a b (state (L k) x) with hD
  have hDcard : ∀ k ∈ (I.erase p).erase q, 2 ^ n ≤ 2 ^ r * (D k).card := by
    intro k hk
    obtain ⟨hkI, hpk, hkq⟩ := hJ k hk
    exact two_pow_le_card_good (hhom p hp k hkI hpk).2 (hhom k hkI q hq hkq).1 (hdense k hkI)
  have hsum : 2 ^ n < ∑ k ∈ (I.erase p).erase q, (D k).card := by
    have hmul : 2 ^ r * 2 ^ n < 2 ^ r * ∑ k ∈ (I.erase p).erase q, (D k).card := by
      calc 2 ^ r * 2 ^ n < ((I.erase p).erase q).card * 2 ^ n :=
            Nat.mul_lt_mul_of_pos_right hJcard (by positivity)
        _ = ∑ _k ∈ (I.erase p).erase q, 2 ^ n := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ k ∈ (I.erase p).erase q, 2 ^ r * (D k).card := sum_le_sum hDcard
        _ = 2 ^ r * ∑ k ∈ (I.erase p).erase q, (D k).card := by rw [mul_sum]
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Two interior directions share a good vertex.
  have hshare : ∃ i ∈ (I.erase p).erase q, ∃ j ∈ (I.erase p).erase q, i < j ∧
      ∃ z, z ∈ D i ∧ z ∈ D j := by
    by_contra hcon
    have hpd : (((I.erase p).erase q : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint D := by
      intro i hi j hj hij
      show Disjoint (D i) (D j)
      rw [disjoint_left]
      intro z hzi hzj
      rcases lt_or_gt_of_ne hij with h | h
      · exact hcon ⟨i, mem_coe.1 hi, j, mem_coe.1 hj, h, z, hzi, hzj⟩
      · exact hcon ⟨j, mem_coe.1 hj, i, mem_coe.1 hi, h, z, hzj, hzi⟩
    have hle : (((I.erase p).erase q).biUnion D).card ≤ 2 ^ n := by
      calc _ ≤ Fintype.card (Finset (Fin n)) := card_le_univ _
        _ = 2 ^ n := by rw [Fintype.card_finset, Fintype.card_fin]
    rw [card_biUnion hpd] at hle
    omega
  obtain ⟨i, hi, j, hj, hij, z, hzi, hzj⟩ := hshare
  obtain ⟨hiI, hpi, hiq⟩ := hJ i hi
  obtain ⟨hjI, hpj, hjq⟩ := hJ j hj
  rw [hD, mem_filter] at hzi hzj
  exact false_of_good hsf hij.ne hpi.ne hpj.ne hiq.ne' hjq.ne' (hrep i hiI) (hrep j hjI)
    (hhom i hiI j hjI hij).1 (hhom i hiI j hjI hij).2 (hhom p hp i hiI hpi).2
    (hhom i hiI q hq hiq).1 (hhom p hp j hjI hpj).2 (hhom j hjI q hq hjq).1 hzi.2 hzj.2

/-- The bound `D_r = (4^r + 1)^{4^r (2^r + 2) + 1}` on the dense directions given by `r`
linear forms. -/
def denseBound (r : ℕ) : ℕ :=
  (4 ^ r + 1) ^ (4 ^ r * (2 ^ r + 2) + 1)

/-- The directions of `G` retaining more than half their edges. -/
def denseDirs (G : Finset (Fin n × Finset (Fin n))) : Finset (Fin n) :=
  univ.filter fun k => 2 ^ n < 4 * (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card

/-- **Dense directions.** Fewer than `(4^r + 1)^{4^r (2^r + 2) + 1}` dense directions of a
square-free `G ⊆ Q_n` have normal forms with `r` linear forms. -/
theorem card_lt_of_isRep {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n)
    (hsf : SquareFree G) {S : Finset (Fin n)} (hS : S ⊆ denseDirs G)
    {L : Fin n → Fin r → Fin n → ZMod 2} {g : Fin n → (Fin r → ZMod 2) → Bool}
    (hrep : ∀ k ∈ S, IsRep G k (L k) (g k)) :
    S.card < denseBound r := by
  by_contra hX
  have hκ : Fintype.card ((Fin r → ZMod 2) × (Fin r → ZMod 2)) = 4 ^ r := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← mul_pow]
    norm_num
  obtain ⟨I, hIS, hIcard, ⟨a, b⟩, hI⟩ := OrderedRamsey.exists_homogeneous
    (fun k l : Fin n => (col (L k) l, col (L l) k)) (2 ^ r + 2) S
    (by rw [hκ]; exact not_lt.mp hX)
  have hle := card_le_of_homogeneous hsf (I := I) (fun k hk => hrep k (hIS hk)) (fun k hk => ?_)
    (fun k hk l hl hkl => Prod.ext_iff.1 (hI k hk l hl hkl))
  · omega
  · have hkX := (mem_filter.1 (hS (hIS hk))).2
    rw [card_filter_rep hGc (hrep k (hIS hk))]
    omega

/-- **Dense directions.** If every direction of a square-free `G ⊆ Q_n` has a normal form with
`r` linear forms, fewer than `(4^r + 1)^{4^r (2^r + 2) + 1}` directions are dense. -/
theorem card_dense_lt {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n)
    (hsf : SquareFree G) {L : Fin n → Fin r → Fin n → ZMod 2}
    {g : Fin n → (Fin r → ZMod 2) → Bool} (hrep : ∀ k, IsRep G k (L k) (g k)) :
    (denseDirs G).card < denseBound r :=
  card_lt_of_isRep hGc hsf subset_rfl fun k _ => hrep k

/-! ### Density -/

/-- **Counting edges by direction.** A dense direction keeps at most `2^{n-1}` edges, the others
at most `2^{n-2}`: `4 |G| ≤ (n + d) 2^n` with `d` dense directions. -/
theorem four_mul_card_le {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n)
    (hn : 0 < n) : 4 * G.card ≤ n * 2 ^ n + (denseDirs G).card * 2 ^ n := by
  have hdir : ∀ k : Fin n, 4 * (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card ≤
      2 ^ n + if k ∈ denseDirs G then 2 ^ n else 0 := by
    intro k
    split_ifs with hk
    · have hsub : (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G) ⊆
          univ.filter fun x : Finset (Fin n) => k ∉ x := by
        intro x hx
        rw [mem_filter] at hx ⊢
        exact ⟨hx.1, mem_cubeEdges.1 (hGc hx.2)⟩
      have h1 := card_le_card hsub
      rw [card_filter_not_mem] at h1
      have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      omega
    · rw [denseDirs, mem_filter] at hk
      have : ¬ 2 ^ n < 4 * (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card :=
        fun h => hk ⟨mem_univ _, h⟩
      omega
  calc 4 * G.card = ∑ k : Fin n, 4 * (univ.filter fun x : Finset (Fin n) => (k, x) ∈ G).card := by
        rw [card_eq_sum_dir G, mul_sum]
    _ ≤ ∑ k : Fin n, (2 ^ n + if k ∈ denseDirs G then 2 ^ n else 0) := sum_le_sum fun k _ => hdir k
    _ = n * 2 ^ n + (denseDirs G).card * 2 ^ n := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite_mem,
          univ_inter, sum_const, smul_eq_mul]

/-- **Density.** `ρ(G) ≤ 1/2 + d/(2n)` with `d` dense directions. -/
theorem density_le {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n) (hn : 0 < n) :
    density G ≤ 1 / 2 + ((denseDirs G).card : ℝ) / (2 * n) := by
  have h := four_mul_card_le hGc hn
  have hcast : (4 * G.card : ℝ) ≤ n * 2 ^ n + (denseDirs G).card * 2 ^ n := by exact_mod_cast h
  have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  rw [h2] at hcast
  rw [density, div_le_iff₀ (mul_pos hN hP)]
  have e : (1 / 2 + ((denseDirs G).card : ℝ) / (2 * n)) * (n * 2 ^ (n - 1)) =
      (n + (denseDirs G).card) * 2 ^ (n - 1) / 2 := by
    field_simp
  rw [e]
  nlinarith

/-- **Bounded linear forms.** If every direction of a square-free `G ⊆ Q_n` retains its edges by a
Boolean function of at most `r` linear forms, then `ρ(G) ≤ 1/2 + D_r/n`. -/
theorem density_le_of_dirFun {G : Finset (Fin n × Finset (Fin n))} (hn : 0 < n)
    (hGc : G ⊆ cubeEdges n) (hsf : SquareFree G) (hdir : ∀ i, DirFunOfLinearForms G r i) :
    density G ≤ 1 / 2 + (denseBound r : ℝ) / n := by
  choose L g hrep using fun i => exists_isRep (hdir i)
  have hX := card_dense_lt hGc hsf hrep
  refine (density_le hGc hn).trans ?_
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hXD : ((denseDirs G).card : ℝ) ≤ (denseBound r : ℝ) := by
    exact_mod_cast hX.le
  have hX0 : (0 : ℝ) ≤ (denseDirs G).card := Nat.cast_nonneg _
  rw [add_le_add_iff_left, div_le_div_iff₀ (by positivity) hN]
  nlinarith

/-- `D_r ≤ 2^{9 r 2^{4r}}` for `r ≥ 1`. -/
theorem denseBound_le (r : ℕ) (hr : 1 ≤ r) : denseBound r ≤ 2 ^ (9 * r * 2 ^ (4 * r)) := by
  have hA : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have h4 : 4 ^ r = 2 ^ r * 2 ^ r := by
    rw [← mul_pow]
    norm_num
  have h16 : 2 ^ (4 * r) = (2 ^ r) ^ 4 := by rw [← pow_mul, mul_comm]
  have hbase : 4 ^ r + 1 ≤ 2 ^ (2 * r + 1) := by
    rw [pow_succ, pow_mul, h4]
    norm_num
    nlinarith
  have hexp : (2 * r + 1) * (4 ^ r * (2 ^ r + 2) + 1) ≤ 9 * r * 2 ^ (4 * r) := by
    rw [h4, h16]
    generalize 2 ^ r = A at hA ⊢
    have hr3 : 2 * r + 1 ≤ 3 * r := by omega
    calc (2 * r + 1) * (A * A * (A + 2) + 1) ≤ (3 * r) * (3 * (A * A * A)) := by
          apply Nat.mul_le_mul hr3
          nlinarith
      _ = 9 * r * (A * A * A) := by ring
      _ ≤ 9 * r * A ^ 4 := by
          apply Nat.mul_le_mul_left
          calc A * A * A = A * A * A * 1 := by ring
            _ ≤ A * A * A * A := Nat.mul_le_mul_left _ (by omega)
            _ = A ^ 4 := by ring
  calc denseBound r
      ≤ (2 ^ (2 * r + 1)) ^ (4 ^ r * (2 ^ r + 2) + 1) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((2 * r + 1) * (4 ^ r * (2 ^ r + 2) + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ (9 * r * 2 ^ (4 * r)) := Nat.pow_le_pow_right (by norm_num) hexp

end LinearForms

open LinearForms in
/-- **PROOF.md Theorem 7, bounded linear forms**: if every direction of a square-free subgraph of
`Q_n` retains edges by a Boolean function of at most `r` linear forms, its density is at most
`1/2 + C_r/n`, with `C_r = (4^r + 1)^{4^r (2^r + 2) + 1}`. -/
theorem linearForms_barrier : Theorem7_linearForms :=
  fun _ => ⟨_, fun _ _ hn hGc hsf hdir => density_le_of_dirFun hn hGc hsf hdir⟩

open LinearForms in
/-- **PROOF.md, §"Quantitative and approximate versions"**: `C_r ≤ 2^{9 r 2^{4r}}` for `r ≥ 1`. -/
theorem linearForms_constantGrowth : Theorem7_constantGrowth := by
  refine ⟨9, fun r hr n G hn hGc hsf hdir => (density_le_of_dirFun hn hGc hsf hdir).trans ?_⟩
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  rw [add_le_add_iff_left]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have e : (9 : ℝ) * r * 2 ^ (4 * r) = ((9 * r * 2 ^ (4 * r) : ℕ) : ℝ) := by push_cast; ring
  rw [e, Real.rpow_natCast]
  exact_mod_cast denseBound_le r hr

end MathProofs.Erdos86.Barriers
