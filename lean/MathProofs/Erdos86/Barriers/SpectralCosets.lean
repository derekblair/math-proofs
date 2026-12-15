import MathProofs.Erdos86.Barriers.QuadraticBias
import MathProofs.Erdos86.Barriers.Supersaturation

/-!
# SPECTRAL.md: directions given by boundedly many affine cosets

`spectral_cosets : Spectral_cosets` proves the `Statements.lean` proposition as stated there: for
fixed `k` and `η > 0`, a square-free `G ⊆ Q_n` has at most `C(k, η)` directions that retain at least
`(1/2 + η) 2^{n-1}` edges and are Boolean functions of membership in at most `k` affine cosets, of
any codimension.

* Cosets (`card_inCoset_mul_le`, `exists_forms`): a coset `L x = v` of rank `d` has at most
  `2^{n-d}` vertices and is cut out by `d` linear forms.
* Truncation (`card_le_of_gap`): suppose no test of the counted directions has rank in `[lo, up)`.
  Keep the tests of rank below `lo` and replace the others by false. The truncated predicates
  define `H` (`truncGraph`); they are Boolean functions of `k lo` linear forms and differ from `G`
  on at most `k 2^{n-up}` vertices per direction (`card_highSet_mul_le`). If `2k < η 2^{up}`, the
  counted directions stay dense in `H`. If `64 K^2 k < 2^{up}` with `K = superBound (k lo)`,
  supersaturation (`Supersaturation.mul_two_pow_le`) leaves at most `K` of them.
* The gap (`gapSeq`, `card_le`): fix `2k + 1` successive intervals `[L_j, L_{j+1})` with `L_{j+1}`
  large enough for both conditions. Each direction has at most `k` tests, so meets at most `k`
  intervals (`card_meets_le`), and some interval is avoided by at least half the counted
  directions. Hence at most
  `2 Σ_{j ≤ 2k} superBound (k L_j)` directions are counted.
-/

namespace MathProofs.Erdos86.Barriers

open Finset Matrix

namespace SpectralCosets

open TransitiveExact LinearForms QuadraticBias Supersaturation

variable {n : ℕ}

/-! ### Cosets -/

/-- Membership of `x` in the coset `L x = v`. -/
def InCoset {c : ℕ} (L : Matrix (Fin c) (Fin n) (ZMod 2)) (v : Fin c → ZMod 2)
    (x : Finset (Fin n)) : Prop :=
  ∀ u, linForm (L u) x = v u

/-- Coset membership is decidable. -/
instance {c : ℕ} (L : Matrix (Fin c) (Fin n) (ZMod 2)) (v : Fin c → ZMod 2) (x : Finset (Fin n)) :
    Decidable (InCoset L v x) :=
  inferInstanceAs (Decidable (∀ u, linForm (L u) x = v u))

/-- The rank of the system `L x = v`: the dimension of the range of `x ↦ L x`. -/
noncomputable def sysRank {c : ℕ} (L : Matrix (Fin c) (Fin n) (ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range L.mulVecLin)

/-- Coset membership is the matrix equation `L vec(x) = v`. -/
theorem inCoset_iff {c : ℕ} {L : Matrix (Fin c) (Fin n) (ZMod 2)} {v : Fin c → ZMod 2}
    {x : Finset (Fin n)} : InCoset L v x ↔ L *ᵥ vec x = v := by
  unfold InCoset
  rw [funext_iff]
  refine forall_congr' fun u => ?_
  show linForm (L u) x = v u ↔ L u ⬝ᵥ vec x = v u
  rw [dotProduct_vec]

/-- **Coset sizes.** A coset of rank `d` has at most `2^{n-d}` vertices. -/
theorem card_inCoset_mul_le {c : ℕ} (L : Matrix (Fin c) (Fin n) (ZMod 2)) (v : Fin c → ZMod 2) :
    (univ.filter fun x : Finset (Fin n) => InCoset L v x).card * 2 ^ sysRank L ≤ 2 ^ n := by
  rcases (univ.filter fun x : Finset (Fin n) => InCoset L v x).eq_empty_or_nonempty with
    h | ⟨x0, hx0⟩
  · rw [h, card_empty, zero_mul]
    exact Nat.zero_le _
  · have hx0' := inCoset_iff.1 (mem_filter.1 hx0).2
    have hle : (univ.filter fun x : Finset (Fin n) => InCoset L v x).card ≤
        (univ.filter fun h : Fin n → ZMod 2 => L *ᵥ h = 0).card := by
      refine card_le_card_of_injOn (fun x => vec x + vec x0) (fun x hx => ?_)
        fun x _ y _ h => vecEquiv.injective (add_right_cancel h)
      rw [mem_coe, mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      show L *ᵥ (vec x + vec x0) = 0
      rw [mulVec_add, inCoset_iff.1 hx.2, hx0', add_self_zero]
    calc _ ≤ _ := Nat.mul_le_mul_right _ hle
      _ = 2 ^ n := card_ker_mul _

/-- **Coset forms.** A coset of rank `d` is cut out by `d` linear forms. -/
theorem exists_forms {c : ℕ} (L : Matrix (Fin c) (Fin n) (ZMod 2)) (v : Fin c → ZMod 2) :
    ∃ (ℓ : Fin (sysRank L) → Fin n → ZMod 2) (F : (Fin (sysRank L) → ZMod 2) → Prop),
      ∀ x, InCoset L v x ↔ F fun s => linForm (ℓ s) x := by
  let b := Module.finBasis (ZMod 2) (LinearMap.range L.mulVecLin)
  let cf : Fin (sysRank L) → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun s =>
    (b.coord s).comp L.mulVecLin.rangeRestrict
  refine ⟨fun s j => cf s fun k => if j = k then 1 else 0,
    fun w => ∃ h : Fin n → ZMod 2, (∀ s, cf s h = w s) ∧ L *ᵥ h = v, fun x => ?_⟩
  have hw : ∀ s, linForm (fun j => cf s fun k => if j = k then 1 else 0) x = cf s (vec x) :=
    fun s => by rw [← dotProduct_vec, ← linearMap_eq_dotProduct]
  simp only [hw]
  constructor
  · intro hx
    exact ⟨vec x, fun s => rfl, inCoset_iff.1 hx⟩
  · rintro ⟨h, hh, hLh⟩
    have hrr : L.mulVecLin.rangeRestrict h = L.mulVecLin.rangeRestrict (vec x) :=
      b.ext_elem fun s => by simpa [cf, Module.Basis.coord_apply] using hh s
    have hLeq : L *ᵥ h = L *ᵥ vec x := congrArg Subtype.val hrr
    exact inCoset_iff.2 (hLeq.symm.trans hLh)

/-- A Boolean function of `d ≤ W` linear forms is a Boolean function of `W` linear forms. -/
theorem exists_pad {d W : ℕ} (hW : d ≤ W) (ℓ : Fin d → Fin n → ZMod 2)
    (F : (Fin d → ZMod 2) → Prop) :
    ∃ (ℓ' : Fin W → Fin n → ZMod 2) (F' : (Fin W → ZMod 2) → Prop),
      ∀ x : Finset (Fin n), (F fun s => linForm (ℓ s) x) ↔ F' fun s => linForm (ℓ' s) x := by
  refine ⟨fun s => if h : (s : ℕ) < d then ℓ ⟨s, h⟩ else 0,
    fun w => F fun t => w (Fin.castLE hW t), fun x => iff_of_eq (congrArg F (funext fun t => ?_))⟩
  simp [t.2]

/-! ### Truncated coset descriptions -/

/-- Coset descriptions of the directions: direction `i` uses `m i ≤ k` tests, and test `t` is the
coset `L i t x = v i t`. -/
structure CosetData (n k : ℕ) where
  /-- The number of tests of each direction. -/
  m : Fin n → ℕ
  /-- The number of equations of each test. -/
  c : ∀ i, Fin (m i) → ℕ
  /-- The equations. -/
  L : ∀ i t, Matrix (Fin (c i t)) (Fin n) (ZMod 2)
  /-- The right-hand sides. -/
  v : ∀ i t, Fin (c i t) → ZMod 2
  /-- The Boolean function of the memberships. -/
  g : ∀ i, (Fin (m i) → Prop) → Prop
  /-- At most `k` tests. -/
  hm : ∀ i, m i ≤ k

namespace CosetData

variable {k : ℕ} (C : CosetData n k)

/-- The predicate of direction `i`. -/
def pred (i : Fin n) (x : Finset (Fin n)) : Prop :=
  C.g i fun t => InCoset (C.L i t) (C.v i t) x

/-- The predicate of direction `i` with the tests of rank at least `lo` replaced by false. -/
def trunc (lo : ℕ) (i : Fin n) (x : Finset (Fin n)) : Prop :=
  C.g i fun t => sysRank (C.L i t) < lo ∧ InCoset (C.L i t) (C.v i t) x

/-- Off the tests of rank at least `lo`, truncation changes nothing. -/
theorem trunc_iff_pred {lo : ℕ} {i : Fin n} {x : Finset (Fin n)}
    (h : ∀ t, InCoset (C.L i t) (C.v i t) x → sysRank (C.L i t) < lo) :
    C.trunc lo i x ↔ C.pred i x :=
  iff_of_eq (congrArg (C.g i) (funext fun t =>
    propext ⟨fun h' => h'.2, fun h' => ⟨h t h', h'⟩⟩))

/-- The truncated predicate of direction `i` is a Boolean function of `m_i lo` linear forms. -/
theorem exists_forms_trunc (lo : ℕ) (i : Fin n) :
    ∃ (ℓ : Fin (C.m i * lo) → Fin n → ZMod 2) (F : (Fin (C.m i * lo) → ZMod 2) → Prop),
      ∀ x, C.trunc lo i x ↔ F fun s => linForm (ℓ s) x := by
  have h : ∀ t, ∃ (ℓ : Fin lo → Fin n → ZMod 2) (F : (Fin lo → ZMod 2) → Prop),
      sysRank (C.L i t) < lo →
        ∀ x, InCoset (C.L i t) (C.v i t) x ↔ F fun s => linForm (ℓ s) x := by
    intro t
    by_cases ht : sysRank (C.L i t) < lo
    · obtain ⟨ℓ0, F0, h0⟩ := exists_forms (C.L i t) (C.v i t)
      obtain ⟨ℓ, F, hF⟩ := exists_pad ht.le ℓ0 F0
      exact ⟨ℓ, F, fun _ x => (h0 x).trans (hF x)⟩
    · exact ⟨0, fun _ => False, fun h' => absurd h' ht⟩
  choose ℓ F hF using h
  refine ⟨fun e => ℓ (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2,
    fun w => C.g i fun t => sysRank (C.L i t) < lo ∧ F t fun s => w (finProdFinEquiv (t, s)),
    fun x => iff_of_eq (congrArg (C.g i) (funext fun t => propext ?_))⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨fun h' => ⟨h'.1, (hF t h'.1 x).1 h'.2⟩, fun h' => ⟨h'.1, (hF t h'.1 x).2 h'.2⟩⟩

open scoped Classical in
/-- The vertices of direction `i` on a test of rank at least `lo`. -/
noncomputable def highSet (lo : ℕ) (i : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun x => ∃ t, InCoset (C.L i t) (C.v i t) x ∧ lo ≤ sysRank (C.L i t)

/-- Membership in `highSet`. -/
theorem mem_highSet {lo : ℕ} {i : Fin n} {x : Finset (Fin n)} :
    x ∈ C.highSet lo i ↔ ∃ t, InCoset (C.L i t) (C.v i t) x ∧ lo ≤ sysRank (C.L i t) := by
  classical
  unfold highSet
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- If no test of direction `i` has rank in `[lo, up)`, at most `k 2^{n-up}` vertices lie on its
tests of rank at least `lo`. -/
theorem card_highSet_mul_le {lo up : ℕ} {i : Fin n}
    (hgap : ∀ t, sysRank (C.L i t) < lo ∨ up ≤ sysRank (C.L i t)) :
    (C.highSet lo i).card * 2 ^ up ≤ k * 2 ^ n := by
  classical
  have hsub : C.highSet lo i ⊆ (univ.filter fun t => lo ≤ sysRank (C.L i t)).biUnion
      fun t => univ.filter fun x => InCoset (C.L i t) (C.v i t) x := by
    intro x hx
    obtain ⟨t, hxt, ht⟩ := C.mem_highSet.1 hx
    exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩, mem_filter.2 ⟨mem_univ _, hxt⟩⟩
  have hone : ∀ t, lo ≤ sysRank (C.L i t) →
      (univ.filter fun x => InCoset (C.L i t) (C.v i t) x).card * 2 ^ up ≤ 2 ^ n := by
    intro t ht
    have hup : up ≤ sysRank (C.L i t) := (hgap t).resolve_left (not_lt.mpr ht)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hup)).trans
      (card_inCoset_mul_le _ _)
  have hcard : (univ.filter fun t => lo ≤ sysRank (C.L i t)).card ≤ k :=
    (card_le_univ _).trans (by rw [Fintype.card_fin]; exact C.hm i)
  calc (C.highSet lo i).card * 2 ^ up
      ≤ (∑ t ∈ univ.filter fun t => lo ≤ sysRank (C.L i t),
          (univ.filter fun x => InCoset (C.L i t) (C.v i t) x).card) * 2 ^ up :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ t ∈ univ.filter fun t => lo ≤ sysRank (C.L i t),
          (univ.filter fun x => InCoset (C.L i t) (C.v i t) x).card * 2 ^ up := sum_mul _ _ _
    _ ≤ ∑ _t ∈ univ.filter fun t => lo ≤ sysRank (C.L i t), 2 ^ n :=
        sum_le_sum fun t ht => hone t (mem_filter.1 ht).2
    _ ≤ k * 2 ^ n := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

open scoped Classical in
/-- The graph of the truncated predicates of the directions in `D`. -/
noncomputable def truncGraph (D : Finset (Fin n)) (lo : ℕ) : Finset (Fin n × Finset (Fin n)) :=
  (cubeEdges n).filter fun e => e.1 ∈ D ∧ C.trunc lo e.1 e.2

/-- Membership in `truncGraph`. -/
theorem mem_truncGraph {D : Finset (Fin n)} {lo : ℕ} {e : Fin n × Finset (Fin n)} :
    e ∈ C.truncGraph D lo ↔ e ∈ cubeEdges n ∧ e.1 ∈ D ∧ C.trunc lo e.1 e.2 := by
  classical
  unfold truncGraph
  rw [mem_filter]

/-- The truncated graph lies in the cube. -/
theorem truncGraph_subset (D : Finset (Fin n)) (lo : ℕ) : C.truncGraph D lo ⊆ cubeEdges n :=
  fun _ he => (C.mem_truncGraph.1 he).1

/-- The truncated directions are Boolean functions of `k lo` linear forms. -/
theorem dirFun_truncGraph {D : Finset (Fin n)} (lo : ℕ) {i : Fin n} (hi : i ∈ D) :
    DirFunOfLinearForms (C.truncGraph D lo) (k * lo) i := by
  obtain ⟨ℓ, F, hF⟩ := C.exists_forms_trunc lo i
  refine ⟨C.m i * lo, Nat.mul_le_mul_right _ (C.hm i), ℓ, F, fun x hx => ?_⟩
  rw [C.mem_truncGraph, mem_cubeEdges, ← hF x]
  exact ⟨fun h => h.2.2, fun h => ⟨hx, hi, h⟩⟩

end CosetData

/-- The coset descriptions of the directions in `T`, gathered into one `CosetData`. -/
theorem exists_cosetData {k : ℕ} {G : Finset (Fin n × Finset (Fin n))} {T : Finset (Fin n)}
    (hT : ∀ i ∈ T, DirFunOfCosets G k i) :
    ∃ C : CosetData n k, ∀ i ∈ T, ∀ x, i ∉ x → ((i, x) ∈ G ↔ C.pred i x) := by
  classical
  have h : ∀ i, ∃ (m : ℕ) (c : Fin m → ℕ) (L : ∀ t, Fin (c t) → Fin n → ZMod 2)
      (v : ∀ t, Fin (c t) → ZMod 2) (g : (Fin m → Prop) → Prop), m ≤ k ∧
        (i ∈ T → ∀ x, i ∉ x → ((i, x) ∈ G ↔ g fun t => ∀ u, linForm (L t u) x = v t u)) := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨m, hm, c, L, v, g, h⟩ := hT i hi
      exact ⟨m, c, L, v, g, hm, fun _ => h⟩
    · exact ⟨0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun _ => False, Nat.zero_le _,
        fun h => absurd h hi⟩
  choose m c L v g hm hrep using h
  exact ⟨⟨m, c, L, v, g, hm⟩, hrep⟩

/-- **Truncation.** Let the directions in `D` of a square-free `G ⊆ Q_n` retain at least
`(1/2 + η) 2^{n-1}` edges each, and be given by coset tests none of whose ranks lies in
`[lo, up)`. If `2k < η 2^{up}` and `64 K^2 k < 2^{up}` for `K = superBound (k lo)`, then
`|D| ≤ K`. -/
theorem card_le_of_gap {k : ℕ} {G : Finset (Fin n × Finset (Fin n))} (hGc : G ⊆ cubeEdges n)
    (hsf : SquareFree G) (C : CosetData n k) {D : Finset (Fin n)}
    (hrep : ∀ i ∈ D, ∀ x, i ∉ x → ((i, x) ∈ G ↔ C.pred i x)) {lo up : ℕ}
    (hgap : ∀ i ∈ D, ∀ t, sysRank (C.L i t) < lo ∨ up ≤ sysRank (C.L i t)) {η : ℝ}
    (hheavy : ∀ i ∈ D, (1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G i : ℝ))
    (hη : (2 * k : ℝ) < η * 2 ^ up) (hK : 64 * superBound (k * lo) ^ 2 * k < 2 ^ up) :
    D.card ≤ superBound (k * lo) := by
  classical
  by_contra hcon
  have hcon : superBound (k * lo) < D.card := not_le.mp hcon
  have hK2 := two_le_superBound (k * lo)
  obtain ⟨i0, -⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hcon)
  have hn : 0 < n := Fin.pos i0
  -- The truncated graph and its normal forms.
  obtain ⟨H, hH⟩ : ∃ H, H = C.truncGraph D lo := ⟨_, rfl⟩
  have hHc : H ⊆ cubeEdges n := hH ▸ C.truncGraph_subset D lo
  have hrepH : ∀ i, ∃ (L' : Fin (k * lo) → Fin n → ZMod 2) (g' : (Fin (k * lo) → ZMod 2) → Bool),
      i ∈ D → IsRep H i L' g' := by
    intro i
    by_cases hi : i ∈ D
    · obtain ⟨L', g', h⟩ := exists_isRep (C.dirFun_truncGraph lo hi)
      exact ⟨L', g', fun _ => hH ▸ h⟩
    · exact ⟨0, fun _ => false, fun h => absurd h hi⟩
  choose L' g' hLg using hrepH
  -- Truncation changes only the vertices on high-rank tests.
  have hlow : ∀ i x, x ∉ C.highSet lo i →
      ∀ t, InCoset (C.L i t) (C.v i t) x → sysRank (C.L i t) < lo :=
    fun i x hx t ht => not_le.mp fun hle => hx (C.mem_highSet.2 ⟨t, ht, hle⟩)
  have hdirH : ∀ i ∈ D, dirCount G i ≤ dirCount H i + (C.highSet lo i).card := by
    intro i hi
    unfold dirCount
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    rw [mem_filter] at hx
    rw [mem_union, mem_filter]
    by_cases hxh : x ∈ C.highSet lo i
    · exact Or.inr hxh
    · have hix : i ∉ x := mem_cubeEdges.1 (hGc hx.2)
      refine Or.inl ⟨mem_univ _, ?_⟩
      rw [hH, C.mem_truncGraph]
      exact ⟨mem_cubeEdges.2 hix, hi,
        (C.trunc_iff_pred (hlow i x hxh)).2 ((hrep i hi x hix).1 hx.2)⟩
  -- The directions in `D` stay dense in `H`.
  have hdense : D ⊆ denseDirs H := by
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h1 := hdirH i hi
    have h2 := C.card_highSet_mul_le (hgap i hi)
    have h3 := hheavy i hi
    have hP : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    have hU : (0 : ℝ) < 2 ^ up := by positivity
    have h2n : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have h2R : ((C.highSet lo i).card : ℝ) * 2 ^ up ≤ k * 2 ^ n := by exact_mod_cast h2
    have hlt : ((C.highSet lo i).card : ℝ) < η * 2 ^ (n - 1) := by
      have : ((C.highSet lo i).card : ℝ) * 2 ^ up < (η * 2 ^ (n - 1)) * 2 ^ up := by
        calc ((C.highSet lo i).card : ℝ) * 2 ^ up ≤ k * 2 ^ n := h2R
          _ = (2 * k) * 2 ^ (n - 1) := by rw [h2n]; ring
          _ < (η * 2 ^ up) * 2 ^ (n - 1) := mul_lt_mul_of_pos_right hη hP
          _ = (η * 2 ^ (n - 1)) * 2 ^ up := by ring
      exact lt_of_mul_lt_mul_right this hU.le
    have h1R : (dirCount G i : ℝ) ≤ dirCount H i + (C.highSet lo i).card := by exact_mod_cast h1
    have : (2 : ℝ) ^ n < 4 * (dirCount H i : ℝ) := by
      rw [h2n]
      linarith
    exact_mod_cast this
  -- Supersaturation.
  have hsup := mul_two_pow_le hHc hsf hdense (fun i hi => hLg i hi) hcon.le
  -- Few deleted edges.
  have hdel : (H \ G).card * 2 ^ up ≤ D.card * (k * 2 ^ n) := by
    have hsub : H \ G ⊆ D.biUnion fun i => (C.highSet lo i).image fun x => (i, x) := by
      rintro ⟨i, x⟩ he
      rw [mem_sdiff, hH, C.mem_truncGraph] at he
      obtain ⟨⟨hix, hi, htr⟩, hG⟩ := he
      refine mem_biUnion.2 ⟨i, hi, mem_image.2 ⟨x, ?_, rfl⟩⟩
      by_contra hx
      exact hG ((hrep i hi x (mem_cubeEdges.1 hix)).2 ((C.trunc_iff_pred (hlow i x hx)).1 htr))
    calc (H \ G).card * 2 ^ up
        ≤ (∑ i ∈ D, ((C.highSet lo i).image fun x => (i, x)).card) * 2 ^ up :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
      _ ≤ (∑ i ∈ D, (C.highSet lo i).card) * 2 ^ up :=
          Nat.mul_le_mul_right _ (sum_le_sum fun i _ => card_image_le)
      _ = ∑ i ∈ D, (C.highSet lo i).card * 2 ^ up := sum_mul _ _ _
      _ ≤ ∑ _i ∈ D, k * 2 ^ n := sum_le_sum fun i hi => C.card_highSet_mul_le (hgap i hi)
      _ = D.card * (k * 2 ^ n) := by rw [sum_const, smul_eq_mul]
  -- `(|D| - 1) 2^{up} ≤ 32 K^2 k |D|`, against `64 K^2 k < 2^{up}`.
  generalize superBound (k * lo) = K at hsup hK hcon hK2
  have hKK : K * (K - 1) ≤ K * K := Nat.mul_le_mul_left _ (Nat.sub_le K 1)
  have step : (D.card * 2 ^ n) * ((D.card - 1) * 2 ^ up) ≤
      (D.card * 2 ^ n) * (32 * (K * K * k) * D.card) := by
    calc (D.card * 2 ^ n) * ((D.card - 1) * 2 ^ up)
        = (D.card * (D.card - 1) * 2 ^ n) * 2 ^ up := by ring
      _ ≤ (K * (K - 1) * (32 * D.card * (H \ G).card)) * 2 ^ up := Nat.mul_le_mul_right _ hsup
      _ ≤ (K * K * (32 * D.card * (H \ G).card)) * 2 ^ up :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKK)
      _ = K * K * 32 * D.card * ((H \ G).card * 2 ^ up) := by ring
      _ ≤ K * K * 32 * D.card * (D.card * (k * 2 ^ n)) := Nat.mul_le_mul_left _ hdel
      _ = (D.card * 2 ^ n) * (32 * (K * K * k) * D.card) := by ring
  have step2 := Nat.le_of_mul_le_mul_left step (Nat.mul_pos (by omega) (by positivity))
  have hK' : 64 * (K * K * k) + 1 ≤ 2 ^ up := by
    have h : 64 * (K * K * k) = 64 * K ^ 2 * k := by ring
    rw [h]
    exact Nat.lt_iff_add_one_le.1 hK
  obtain ⟨e, he⟩ : ∃ e, D.card = e + 3 := ⟨D.card - 3, by omega⟩
  rw [he, show e + 3 - 1 = e + 2 by omega] at step2
  have h5 := Nat.mul_le_mul_left (e + 2) hK'
  generalize K * K * k = X at step2 h5
  nlinarith [Nat.zero_le (X * e)]

/-! ### The gap -/

/-- The rank thresholds `L_0 = 1 < L_1 < ⋯`: `L_{j+1}` exceeds `64 K_j^2 k` and `2k/η`, where
`K_j = superBound (k L_j)`. -/
noncomputable def gapSeq (k : ℕ) (η : ℝ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => gapSeq k η j + 64 * superBound (k * gapSeq k η j) ^ 2 * k +
      ⌈2 * (k : ℝ) / η⌉₊ + 1

/-- The thresholds increase. -/
theorem gapSeq_strictMono (k : ℕ) (η : ℝ) : StrictMono (gapSeq k η) :=
  strictMono_nat_of_lt_succ fun j => by
    show gapSeq k η j < gapSeq k η j + 64 * superBound (k * gapSeq k η j) ^ 2 * k +
      ⌈2 * (k : ℝ) / η⌉₊ + 1
    omega

/-- `64 K_j^2 k < 2^{L_{j+1}}`. -/
theorem gapSeq_superBound (k : ℕ) (η : ℝ) (j : ℕ) :
    64 * superBound (k * gapSeq k η j) ^ 2 * k < 2 ^ gapSeq k η (j + 1) := by
  have h : 64 * superBound (k * gapSeq k η j) ^ 2 * k < gapSeq k η (j + 1) := by
    show _ < gapSeq k η j + 64 * superBound (k * gapSeq k η j) ^ 2 * k +
      ⌈2 * (k : ℝ) / η⌉₊ + 1
    omega
  exact h.trans Nat.lt_two_pow_self

/-- `2k < η 2^{L_{j+1}}`. -/
theorem gapSeq_eta (k : ℕ) {η : ℝ} (hη : 0 < η) (j : ℕ) :
    (2 * k : ℝ) < η * 2 ^ gapSeq k η (j + 1) := by
  have h1 : ⌈2 * (k : ℝ) / η⌉₊ < gapSeq k η (j + 1) := by
    show _ < gapSeq k η j + 64 * superBound (k * gapSeq k η j) ^ 2 * k +
      ⌈2 * (k : ℝ) / η⌉₊ + 1
    omega
  have h1R : (⌈2 * (k : ℝ) / η⌉₊ : ℝ) < gapSeq k η (j + 1) := by exact_mod_cast h1
  have h2 : ((gapSeq k η (j + 1) : ℕ) : ℝ) < 2 ^ gapSeq k η (j + 1) := by
    exact_mod_cast Nat.lt_two_pow_self
  have h3 := Nat.le_ceil (2 * (k : ℝ) / η)
  rw [div_le_iff₀ hη] at h3
  nlinarith

/-- Direction `i` meets the rank interval `[L_j, L_{j+1})`: one of its tests has rank there. -/
def CosetData.Meets {k : ℕ} (C : CosetData n k) (η : ℝ) (i : Fin n) (j : ℕ) : Prop :=
  ∃ t, gapSeq k η j ≤ sysRank (C.L i t) ∧ sysRank (C.L i t) < gapSeq k η (j + 1)

open scoped Classical in
/-- Each test has its rank in at most one interval, so a direction meets at most `k` of them. -/
theorem CosetData.card_meets_le {k : ℕ} (C : CosetData n k) (η : ℝ) (i : Fin n)
    (J : Finset ℕ) : (J.filter (C.Meets η i)).card ≤ k := by
  classical
  have hsub : J.filter (C.Meets η i) ⊆ (univ : Finset (Fin (C.m i))).biUnion fun t =>
      J.filter fun j =>
        gapSeq k η j ≤ sysRank (C.L i t) ∧ sysRank (C.L i t) < gapSeq k η (j + 1) := by
    intro j hj
    obtain ⟨hjJ, t, ht⟩ := mem_filter.1 hj
    exact mem_biUnion.2 ⟨t, mem_univ _, mem_filter.2 ⟨hjJ, ht⟩⟩
  have hone : ∀ t : Fin (C.m i), (J.filter fun j =>
      gapSeq k η j ≤ sysRank (C.L i t) ∧ sysRank (C.L i t) < gapSeq k η (j + 1)).card ≤ 1 := by
    intro t
    refine card_le_one.2 fun j hj j' hj' => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hj
    obtain ⟨-, h1', h2'⟩ := mem_filter.1 hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (gapSeq_strictMono k η).monotone (show j + 1 ≤ j' from h)
      omega
    · have := (gapSeq_strictMono k η).monotone (show j' + 1 ≤ j from h)
      omega
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _t : Fin (C.m i), 1 := sum_le_sum fun t _ => hone t
    _ = C.m i := by simp
    _ ≤ k := C.hm i

/-- **The coset barrier.** If every direction in `T` of a square-free `G ⊆ Q_n` retains at least
`(1/2 + η) 2^{n-1}` edges and is a Boolean function of membership in at most `k` affine cosets,
then `|T| ≤ 2 Σ_{j ≤ 2k} superBound (k L_j)`. -/
theorem card_le {k : ℕ} {η : ℝ} (hη : 0 < η) {G : Finset (Fin n × Finset (Fin n))}
    (hGc : G ⊆ cubeEdges n) (hsf : SquareFree G) {T : Finset (Fin n)}
    (hT : ∀ i ∈ T, (1 / 2 + η) * 2 ^ (n - 1) ≤ (dirCount G i : ℝ) ∧ DirFunOfCosets G k i) :
    T.card ≤ 2 * ∑ j ∈ range (2 * k + 1), superBound (k * gapSeq k η j) := by
  classical
  obtain ⟨C, hC⟩ := exists_cosetData fun i hi => (hT i hi).2
  -- Some interval is met by few directions.
  have hsum : ∑ j ∈ range (2 * k + 1), (T.filter fun i => C.Meets η i j).card ≤ T.card * k := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (C.Meets η) (s := T)
      (t := range (2 * k + 1))
    calc ∑ j ∈ range (2 * k + 1), (T.filter fun i => C.Meets η i j).card
        = ∑ i ∈ T, ((range (2 * k + 1)).filter (C.Meets η i)).card := h.symm
      _ ≤ ∑ _i ∈ T, k := sum_le_sum fun i _ => C.card_meets_le η i _
      _ = T.card * k := by rw [sum_const, smul_eq_mul]
  have hle : ∑ j ∈ range (2 * k + 1), (2 * k + 1) * (T.filter fun i => C.Meets η i j).card ≤
      ∑ _j ∈ range (2 * k + 1), T.card * k := by
    rw [← mul_sum, sum_const, card_range, smul_eq_mul]
    exact Nat.mul_le_mul_left _ hsum
  obtain ⟨j, hj, hjle⟩ := exists_le_of_sum_le nonempty_range_add_one hle
  have hjle : (2 * k + 1) * (T.filter fun i => C.Meets η i j).card ≤ T.card * k := hjle
  -- The directions avoiding interval `j`.
  have hD := card_le_of_gap hGc hsf C (D := T.filter fun i => ¬ C.Meets η i j)
    (fun i hi x hx => hC i (mem_filter.1 hi).1 x hx) (lo := gapSeq k η j)
    (up := gapSeq k η (j + 1))
    (fun i hi t => by
      have hni := (mem_filter.1 hi).2
      by_contra hcon
      exact hni ⟨t, not_lt.mp fun h => hcon (Or.inl h),
        not_le.mp fun h => hcon (Or.inr h)⟩)
    (fun i hi => (hT i (mem_filter.1 hi).1).1) (gapSeq_eta k hη j) (gapSeq_superBound k η j)
  have hsplit := card_filter_add_card_filter_not (s := T) (C.Meets η · j)
  have hhalf : T.card ≤ 2 * (T.filter fun i => ¬ C.Meets η i j).card := by
    rw [← hsplit] at hjle
    have hle' : (T.filter fun i => C.Meets η i j).card * (k + 1) ≤
        (T.filter fun i => ¬ C.Meets η i j).card * (k + 1) := by
      linarith
    have := Nat.le_of_mul_le_mul_right hle' (Nat.succ_pos k)
    omega
  calc T.card ≤ 2 * (T.filter fun i => ¬ C.Meets η i j).card := hhalf
    _ ≤ 2 * superBound (k * gapSeq k η j) := Nat.mul_le_mul_left _ hD
    _ ≤ 2 * ∑ j ∈ range (2 * k + 1), superBound (k * gapSeq k η j) :=
        Nat.mul_le_mul_left _ (single_le_sum (f := fun j => superBound (k * gapSeq k η j))
          (fun _ _ => Nat.zero_le _) hj)

end SpectralCosets

open SpectralCosets in
open scoped Classical in
/-- **SPECTRAL.md, coset form of the Theorem**: for fixed `k` and `η > 0`, in any square-free cube
subgraph at most `C(k, η)` directions both retain at least `1/2 + η` of their edges and are Boolean
functions of membership in at most `k` affine cosets, with no bound on the codimensions. -/
theorem spectral_cosets : Spectral_cosets := fun _ _ hη =>
  ⟨_, fun _ _ hGc hsf => card_le hη hGc hsf fun _ hi => (mem_filter.1 hi).2⟩

end MathProofs.Erdos86.Barriers
