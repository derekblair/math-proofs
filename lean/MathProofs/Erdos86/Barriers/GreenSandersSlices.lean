import MathProofs.Erdos86.Barriers.GreenSandersTheorem
import MathProofs.Erdos86.Barriers.SpectralConditional

/-!
# SPECTRAL.md from Green–Sanders Lemma 5.3

The direction-`i` predicate of `G` is a `{0,1}`-valued function `sliceFun G i` on `𝔽₂` vectors
indexed by the bits other than `i` (`enc`, `dec`). Its Walsh–Fourier coefficients are the
`fourierCoeff G i S` (`fourierCoeff_eq_fhat`), so its algebra norm is `algebraNorm G i`
(`anorm_sliceFun`), and a coset of a subgroup is the solution set of the linear system given by
the annihilator of the subgroup (`dirFunOfCosets_of_cosetDetermined`). The Green–Sanders theorem
for Boolean functions (`greenSanders_boolean`) therefore yields `GreenSandersDir`, and with it
`Spectral_main`, `Spectral_bounded` and `Spectral_linear`, from Green–Sanders Lemma 5.3
(`ArithConnectedConcentration`) as the only hypothesis. `SpectralTheorem` discharges it with
`ArithConcentration`.
-/

namespace MathProofs.Erdos86.Barriers.GreenSanders

open Finset

/-- `a + b = 0` forces `a = b` in `ZMod 2`. -/
lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc a = a + (b + b) := by rw [zmod2_add_self, add_zero]
    _ = a + b + b := (add_assoc a b b).symm
    _ = b := by rw [h, zero_add]

/-- Membership in a subgroup is orthogonality to its annihilator. -/
lemma mem_iff_forall_ann {ι : Type} [Fintype ι] [DecidableEq ι] {H : Sub ι} {z : V ι} :
    z ∈ H.carrier ↔ ∀ ρ ∈ (ann H).carrier, dot z ρ = 0 := by
  conv_lhs => rw [← ann_ann H]
  exact mem_ann

variable {n : ℕ}

/-- The bits other than bit `i`. -/
abbrev Rest (i : Fin n) := {j : Fin n // j ≠ i}

/-- The bit vector of a vertex `x`, with bit `i` removed. -/
def enc (i : Fin n) (x : Finset (Fin n)) : V (Rest i) := fun j => if j.1 ∈ x then 1 else 0

/-- The vertex with bit `i` clear and the other bits given by `v`. -/
def dec (i : Fin n) (v : V (Rest i)) : Finset (Fin n) :=
  (univ.filter fun j : Rest i => v j = 1).map (Function.Embedding.subtype _)

/-- A frequency on the bits other than `i`, as a coefficient vector on all bits with bit `i`
coefficient `0`. -/
def lift (i : Fin n) (r : V (Rest i)) : Fin n → ZMod 2 := fun j =>
  if h : j = i then 0 else r ⟨j, h⟩

/-- The direction-`i` predicate of `G` as a function on the bits other than `i`. -/
noncomputable def sliceFun (G : Finset (Fin n × Finset (Fin n))) (i : Fin n) (v : V (Rest i)) :
    ℝ :=
  if (i, dec i v) ∈ G then 1 else 0

/-- Membership in `dec i v`. -/
lemma mem_dec {i : Fin n} {v : V (Rest i)} {j : Fin n} :
    j ∈ dec i v ↔ ∃ h : j ≠ i, v ⟨j, h⟩ = 1 := by
  simp only [dec, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨j, h⟩, hv, rfl⟩

/-- Bit `i` of `dec i v` is clear. -/
lemma notMem_dec (i : Fin n) (v : V (Rest i)) : i ∉ dec i v := fun h => by
  obtain ⟨h', -⟩ := mem_dec.1 h
  exact h' rfl

/-- `dec i v` avoids bit `i`. -/
lemma dec_mem_powerset (i : Fin n) (v : V (Rest i)) : dec i v ∈ (univ.erase i).powerset :=
  mem_powerset.2 fun j hj => by
    obtain ⟨h, -⟩ := mem_dec.1 hj
    exact mem_erase.2 ⟨h, mem_univ _⟩

/-- A set of bits other than `i` avoids bit `i`. -/
lemma notMem_of_mem_powerset_erase {i : Fin n} {x : Finset (Fin n)}
    (hx : x ∈ (univ.erase i).powerset) : i ∉ x := fun h => by
  simpa using mem_powerset.1 hx h

/-- `dec i` inverts `enc i` on vertices with bit `i` clear. -/
lemma dec_enc {i : Fin n} {x : Finset (Fin n)} (hx : i ∉ x) : dec i (enc i x) = x := by
  ext j
  rw [mem_dec]
  constructor
  · rintro ⟨h, hv⟩
    by_contra hj
    have h0 : enc i x ⟨j, h⟩ = 0 := by simp [enc, hj]
    exact zmod2_one_ne_zero (hv.symm.trans h0)
  · intro hj
    exact ⟨fun h => hx (h ▸ hj), by simp [enc, hj]⟩

/-- `enc i` inverts `dec i`. -/
lemma enc_dec {i : Fin n} (v : V (Rest i)) : enc i (dec i v) = v := by
  funext j
  rcases zmod2_cases (v j) with h | h
  · have hj : j.1 ∉ dec i v := fun hj => by
      obtain ⟨_, hv⟩ := mem_dec.1 hj
      exact zmod2_one_ne_zero (hv.symm.trans h)
    simp [enc, hj, h]
  · have hj : j.1 ∈ dec i v := mem_dec.2 ⟨j.2, h⟩
    simp [enc, hj, h]

/-- Sums over the vertices with bit `i` clear are sums over `V (Rest i)`. -/
lemma sum_powerset_eq_sum_V (i : Fin n) {β : Type} [AddCommMonoid β] (g : Finset (Fin n) → β) :
    ∑ x ∈ (univ.erase i).powerset, g x = ∑ v : V (Rest i), g (dec i v) :=
  sum_nbij' (enc i) (dec i) (fun _ _ => mem_univ _) (fun v _ => dec_mem_powerset i v)
    (fun _ hx => dec_enc (notMem_of_mem_powerset_erase hx)) (fun v _ => enc_dec v)
    (fun _ hx => by rw [dec_enc (notMem_of_mem_powerset_erase hx)])

/-- There are `2^{n-1}` vectors on the bits other than `i`. -/
lemma card_V_rest (i : Fin n) : (Fintype.card (V (Rest i)) : ℝ) = 2 ^ (n - 1) := by
  have h : Fintype.card (V (Rest i)) = ((univ : Finset (Fin n)).erase i).powerset.card := by
    rw [← card_univ]
    exact card_nbij' (dec i) (enc i) (fun v _ => dec_mem_powerset i v) (fun _ _ => mem_univ _)
      (fun v _ => enc_dec v) (fun _ hx => dec_enc (notMem_of_mem_powerset_erase hx))
  rw [h, card_powerset, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]

/-- The subtype of bits other than `i` that lie in `T`, mapped back into `Fin n`, is `T`. -/
lemma map_filter_rest {i : Fin n} {T : Finset (Fin n)} (hT : i ∉ T) :
    (univ.filter fun j : Rest i => j.1 ∈ T).map (Function.Embedding.subtype _) = T := by
  ext j
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hj
    exact ⟨⟨j, fun h => hT (h ▸ hj)⟩, hj, rfl⟩

/-- The pairing of two encoded vertices is the parity of their common bits. -/
lemma dot_enc_enc {i : Fin n} {S x : Finset (Fin n)} (hS : i ∉ S) :
    dot (enc i S) (enc i x) = ((S ∩ x).card : ZMod 2) := by
  have e : ∀ j : Rest i, enc i S j * enc i x j = if j.1 ∈ S ∩ x then 1 else 0 := by
    intro j
    by_cases h1 : j.1 ∈ S <;> by_cases h2 : j.1 ∈ x <;> simp [enc, h1, h2]
  have hT : i ∉ S ∩ x := fun h => hS (mem_inter.1 h).1
  rw [dot, sum_congr rfl fun j _ => e j, sum_boole, ← card_map (Function.Embedding.subtype _),
    map_filter_rest hT]

/-- `sgn k = (-1)^k`. -/
lemma sgn_natCast (k : ℕ) : sgn (k : ZMod 2) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, sgn_add, ih, sgn_one, pow_succ]

/-- The character of two encoded vertices is `(-1)^{|S ∩ x|}`. -/
lemma chi_enc_enc {i : Fin n} {S x : Finset (Fin n)} (hS : i ∉ S) :
    chi (enc i S) (enc i x) = (-1) ^ (S ∩ x).card := by
  rw [chi, dot_enc_enc hS, sgn_natCast]

/-- The linear form of a lifted frequency is the pairing with the encoded vertex. -/
lemma linForm_lift {i : Fin n} {x : Finset (Fin n)} (hx : i ∉ x) (r : V (Rest i)) :
    linForm (lift i r) x = dot r (enc i x) := by
  have h1 : dot r (enc i x) =
      ∑ j : Rest i, (fun j : Fin n => if j ∈ x then lift i r j else 0) j.1 := by
    rw [dot]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 ∈ x <;> simp [enc, lift, hj, j.2]
  have hxe : (univ.erase i) ∩ x = x :=
    inter_eq_right.2 fun j hj => mem_erase.2 ⟨fun h => hx (h ▸ hj), mem_univ _⟩
  rw [h1, ← sum_subtype (univ.erase i) (fun j => by simp)
    (fun j : Fin n => if j ∈ x then lift i r j else 0), sum_ite_mem, hxe, linForm]

/-- **The Fourier coefficients of a direction** are those of its slice function. -/
lemma fourierCoeff_eq_fhat (G : Finset (Fin n × Finset (Fin n))) (i : Fin n)
    {S : Finset (Fin n)} (hS : i ∉ S) : fourierCoeff G i S = fhat (sliceFun G i) (enc i S) := by
  rw [fourierCoeff, fhat, card_V_rest, sum_powerset_eq_sum_V i]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [sliceFun, ← chi_enc_enc hS, enc_dec]

/-- **The algebra norm of a direction** is that of its slice function. -/
lemma anorm_sliceFun (G : Finset (Fin n × Finset (Fin n))) (i : Fin n) :
    anorm (sliceFun G i) = algebraNorm G i := by
  rw [algebraNorm, sum_powerset_eq_sum_V i, anorm]
  refine sum_congr rfl fun v _ => ?_
  rw [fourierCoeff_eq_fhat G i (notMem_dec i v), enc_dec]

/-- **Cosets are affine systems.** If the slice function of a direction is a function of
membership in at most `k` cosets, the direction has the form `DirFunOfCosets G k i`: the `t`-th
coset `{z : z + y ∈ H}` is the solution set of `ρ · z = ρ · y` for `ρ` in the annihilator of
`H`. -/
theorem dirFunOfCosets_of_cosetDetermined {G : Finset (Fin n × Finset (Fin n))} {i : Fin n}
    {k : ℕ} (h : CosetDetermined k (sliceFun G i)) : DirFunOfCosets G k i := by
  obtain ⟨𝒞, hcard, hcos, hdet⟩ := h
  choose H y hHy using hcos
  obtain ⟨e, -⟩ : ∃ e : 𝒞 ≃ Fin 𝒞.card, True := ⟨𝒞.equivFin, trivial⟩
  have key : ∀ (C : Finset (V (Rest i))) (hC : C ∈ 𝒞) (x : Finset (Fin n)), i ∉ x →
      (enc i x ∈ C ↔ ∀ u : Fin (ann (H C hC)).carrier.card,
        linForm (lift i ((ann (H C hC)).carrier.equivFin.symm u).1) x =
          dot ((ann (H C hC)).carrier.equivFin.symm u).1 (y C hC)) := by
    intro C hC x hx
    rw [hHy C hC, mem_iff_forall_ann]
    constructor
    · intro h u
      have h1 := h _ ((ann (H C hC)).carrier.equivFin.symm u).2
      rw [dot_add_left, dot_comm (enc i x), dot_comm (y C hC)] at h1
      rw [linForm_lift hx]
      exact zmod2_eq_of_add_eq_zero h1
    · intro h ρ hρ
      have h1 := h ((ann (H C hC)).carrier.equivFin ⟨ρ, hρ⟩)
      simp only [Equiv.symm_apply_apply] at h1
      rw [linForm_lift hx] at h1
      rw [dot_add_left, dot_comm (enc i x), dot_comm (y C hC), h1, zmod2_add_self]
  refine ⟨𝒞.card, hcard, fun t => (ann (H _ (e.symm t).2)).carrier.card,
    fun t u => lift i ((ann (H _ (e.symm t).2)).carrier.equivFin.symm u).1,
    fun t u => dot ((ann (H _ (e.symm t).2)).carrier.equivFin.symm u).1 (y _ (e.symm t).2),
    fun P => ∃ x' : Finset (Fin n), i ∉ x' ∧ (i, x') ∈ G ∧ ∀ t, (P t ↔ enc i x' ∈ (e.symm t).1),
    fun x hx => ?_⟩
  beta_reduce
  constructor
  · intro hG
    exact ⟨x, hx, hG, fun t => (key _ (e.symm t).2 x hx).symm⟩
  · rintro ⟨x', hx', hG', hiff⟩
    have hsame : ∀ C ∈ 𝒞, enc i x ∈ C ↔ enc i x' ∈ C := by
      intro C hC
      have h1 := hiff (e ⟨C, hC⟩)
      have h2 := key _ (e.symm (e ⟨C, hC⟩)).2 x hx
      rw [Equiv.symm_apply_apply] at h1 h2
      exact h2.trans h1
    have h3 := hdet (enc i x) (enc i x') hsame
    simp only [sliceFun, dec_enc hx, dec_enc hx', hG', ite_true] at h3
    by_contra hn
    simp [hn] at h3

end MathProofs.Erdos86.Barriers.GreenSanders

namespace MathProofs.Erdos86.Barriers

/-- **`GreenSandersDir` from Green–Sanders Lemma 5.3**: the direction-`i` predicate is a
`{0,1}`-valued function on `𝔽₂^{n-1}` of algebra norm `algebraNorm G i`. -/
theorem greenSandersDir_of_concentration (hAC : GreenSanders.ArithConnectedConcentration) :
    GreenSandersDir := by
  intro M
  obtain ⟨k, hk⟩ := GreenSanders.greenSanders_boolean hAC M
  refine ⟨k, fun n G i hG => GreenSanders.dirFunOfCosets_of_cosetDetermined
    (hk (GreenSanders.Rest i) (GreenSanders.sliceFun G i) (fun v => ?_) ?_)⟩
  · by_cases h : (i, GreenSanders.dec i v) ∈ G <;> simp [GreenSanders.sliceFun, h]
  · rw [GreenSanders.anorm_sliceFun]
    exact hG

/-- **SPECTRAL.md, Theorem**, first assertion, from Green–Sanders Lemma 5.3. -/
theorem spectral_main_of_concentration (hAC : GreenSanders.ArithConnectedConcentration) :
    Spectral_main :=
  spectral_main_of_greenSanders (greenSandersDir_of_concentration hAC)

/-- **SPECTRAL.md, Theorem**, "In particular", from Green–Sanders Lemma 5.3. -/
theorem spectral_bounded_of_concentration (hAC : GreenSanders.ArithConnectedConcentration) :
    Spectral_bounded :=
  spectral_bounded_of_main (spectral_main_of_concentration hAC)

/-- **SPECTRAL.md, Theorem**, "More explicitly", from Green–Sanders Lemma 5.3. -/
theorem spectral_linear_of_concentration (hAC : GreenSanders.ArithConnectedConcentration) :
    Spectral_linear :=
  spectral_linear_of_main (spectral_main_of_concentration hAC)

end MathProofs.Erdos86.Barriers
