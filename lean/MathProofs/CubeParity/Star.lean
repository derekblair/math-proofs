import MathProofs.CubeParity.Moment

/-!
# The prescribed-star problem

Represent a cube by two leaf facets and the matching in the center direction.
The parity condition determines the upper leaf edges. A matching edge with
positive sign is called a hole. Switching a vertex in one layer also changes
the matching sign there. In odd leaf dimension one of the layers gives a
switch that fills the hole without decreasing the number of positive edges.
-/

namespace CubeParity

/-- The leaf squares have negative product. Mixed squares have positive
product and must contain a negative edge. When both center edges are
positive, the mixed parity condition makes the two leaf signs equal,
so requiring the lower sign to be negative suffices. -/
structure StarSigning (ι : Type) [DecidableEq ι] where
  lower : Signing ι
  upper : Signing ι
  center : Vertex ι → ℤ
  unit : ∀ x, center x = 1 ∨ center x = -1
  fully_lower : Fully lower
  fully_upper : Fully upper
  mixed : ∀ x i, upper.edge x i = center x * lower.edge x i * center (flip i x)
  clean : ∀ x i, center x = 1 → center (flip i x) = 1 → lower.edge x i = -1

variable {ι : Type} [DecidableEq ι]

namespace StarSigning

/-- Duplicate a fully frustrated leaf signing with negative matching edges. -/
def double {A : Signing ι} (hA : Fully A) : StarSigning ι where
  lower := A
  upper := A
  center := fun _ => -1
  unit _ := Or.inr rfl
  fully_lower := hA
  fully_upper := hA
  mixed _ _ := by ring
  clean _ _ := by norm_num

private def exchange (S : StarSigning ι) : StarSigning ι where
  lower := S.upper
  upper := S.lower
  center := S.center
  unit := S.unit
  fully_lower := S.fully_upper
  fully_upper := S.fully_lower
  mixed x i := by
    rw [S.mixed]
    rcases S.unit x with h | h <;> rcases S.unit (flip i x) with g | g <;>
      rw [h, g] <;> ring
  clean x i hx hy := by
    rw [S.mixed, S.clean x i hx hy, hx, hy]
    norm_num

variable [Fintype ι]

def holes (S : StarSigning ι) : ℤ :=
  ∑ x, if S.center x = 1 then (1 : ℤ) else 0

/-- Number of positive edges, counting each undirected edge once. -/
def count (S : StarSigning ι) : ℤ := positive S.lower + positive S.upper + S.holes

theorem count_double {A : Signing ι} (hA : Fully A) :
    (double hA).count = 2 * positive A := by
  norm_num [count, holes, double, two_mul]

private theorem holes_nonneg (S : StarSigning ι) : 0 ≤ S.holes := by
  unfold holes
  exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

private theorem count_exchange (S : StarSigning ι) : S.exchange.count = S.count := by
  change positive S.upper + positive S.lower + S.holes = _
  rw [add_comm (positive S.upper)]
  rfl

private def toggle (x y : Vertex ι) : ℤ := if y = x then -1 else 1

omit [DecidableEq ι] in
private theorem toggle_unit (x y : Vertex ι) : toggle x y = 1 ∨ toggle x y = -1 := by
  unfold toggle
  split <;> simp

private def switched (A : Signing ι) (x : Vertex ι) : Signing ι where
  edge y i := toggle x y * A.edge y i * toggle x (flip i y)
  unit y i := by
    rcases toggle_unit x y with h | h <;> rcases toggle_unit x (flip i y) with g | g <;>
      rcases A.unit y i with e | e <;> norm_num [h, g, e]
  symm y i := by rw [flip_flip, A.symm]; ring

private theorem switched_path (A : Signing ι) (x y : Vertex ι) (i j : ι) :
    (switched A x).edge y i * (switched A x).edge (flip i y) j =
    toggle x y * (A.edge y i * A.edge (flip i y) j) * toggle x (flip j (flip i y)) := by
  simp only [switched]
  rcases toggle_unit x (flip i y) with h | h <;> rw [h] <;> ring

private theorem switched_fully {A : Signing ι} (hA : Fully A) (x : Vertex ι) :
    Fully (switched A x) := by
  intro y i j hij
  rw [switched_path, switched_path, hA y i j hij, flip_comm j i y]
  ring

private theorem unchanged_if_positive {S : StarSigning ι} {x : Vertex ι}
    (hx : S.center x = 1) (y : Vertex ι) (hy : toggle x y * S.center y = 1) :
    toggle x y = 1 ∧ S.center y = 1 := by
  by_cases h : y = x
  · subst y; norm_num [toggle, hx] at hy
  · simpa [toggle, h] using hy

/-- Switch only the lower vertex at a hole, including its center edge. -/
private def fill (S : StarSigning ι) (x : Vertex ι) (hx : S.center x = 1) : StarSigning ι where
  lower := switched S.lower x
  upper := S.upper
  center y := toggle x y * S.center y
  unit y := by
    rcases toggle_unit x y with h | h <;> rcases S.unit y with g | g <;> norm_num [h, g]
  fully_lower := switched_fully S.fully_lower x
  fully_upper := S.fully_upper
  mixed y i := by
    simp only [switched, S.mixed]
    rcases toggle_unit x y with h | h <;> rcases toggle_unit x (flip i y) with g | g <;>
      rw [h, g] <;> ring
  clean y i hy hz := by
    obtain ⟨a, b⟩ := unchanged_if_positive hx y hy
    obtain ⟨c, d⟩ := unchanged_if_positive hx (flip i y) hz
    simp [switched, a, c, S.clean y i b d]

private theorem holes_fill (S : StarSigning ι) (x : Vertex ι) (hx : S.center x = 1) :
    (S.fill x hx).holes = S.holes - 1 := by
  have step (y : Vertex ι) : (if (S.fill x hx).center y = 1 then (1 : ℤ) else 0) =
      (if S.center y = 1 then 1 else 0) - (if y = x then 1 else 0) := by
    by_cases h : y = x
    · subst y; norm_num [fill, toggle, hx]
    · simp [fill, toggle, h]
  simp only [holes, step, Finset.sum_sub_distrib]
  simp

omit [Fintype ι] in
private theorem flip_ne_self (i : ι) (x : Vertex ι) : flip i x ≠ x := by
  intro h
  have hx := congrFun h i
  rw [flip_same] at hx
  cases e : x i <;> simp [e] at hx

private theorem switch_delta (A : Signing ι) (x y : Vertex ι) (i : ι) :
    (switched A x).edge y i = A.edge y i -
      (if y = x then 2 * A.edge x i else 0) -
      (if y = flip i x then 2 * A.edge x i else 0) := by
  by_cases h : y = x
  · subst y
    simp [switched, toggle, flip_ne_self i x, (flip_ne_self i x).symm]
    ring
  by_cases g : y = flip i x
  · subst y
    simp [switched, toggle, flip_ne_self i x, A.symm]
    ring
  have t : flip i y ≠ x := fun e => g (by rw [← e, flip_flip])
  simp [switched, toggle, h, g, t]

private theorem score_switched (A : Signing ι) (x : Vertex ι) :
    score (switched A x) = score A - 4 * degree A x := by
  unfold score degree
  simp only [switch_delta, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun y i => if y = x then 2 * A.edge x i else 0),
      Finset.sum_comm (f := fun y i => if y = flip i x then 2 * A.edge x i else 0)]
  simp [← Finset.mul_sum]
  ring

private theorem positive_switched (A : Signing ι) (x : Vertex ι) :
    positive (switched A x) = positive A - degree A x := by
  have h := four_positive (switched A x)
  rw [score_switched] at h
  have g := four_positive A
  omega

private theorem remove_lower (S : StarSigning ι) (x : Vertex ι) (hx : S.center x = 1)
    (hl : degree S.lower x ≤ -1) :
    ∃ T : StarSigning ι, S.count ≤ T.count ∧ T.holes = S.holes - 1 := by
  refine ⟨S.fill x hx, ?_, S.holes_fill x hx⟩
  unfold count
  rw [holes_fill]
  change _ ≤ positive (switched S.lower x) + positive S.upper + _
  rw [positive_switched]
  omega

/-- A hole sees a nonpositive sum of the two layer degrees. -/
private theorem degree_add_le (S : StarSigning ι) (x : Vertex ι) (hx : S.center x = 1) :
    degree S.lower x + degree S.upper x ≤ 0 := by
  unfold degree
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i _
  rw [S.mixed, hx]
  rcases S.unit (flip i x) with g | g
  · rw [S.clean x i hx g, g]
    norm_num
  · simp [g]

/-- For odd leaf dimension at least one of the two degrees is at most
minus one. Switching there recovers the cost of the center edge. -/
theorem remove_hole (S : StarSigning ι) (hn : Odd (Fintype.card ι))
    (x : Vertex ι) (hx : S.center x = 1) :
    ∃ T : StarSigning ι, S.count ≤ T.count ∧ T.holes = S.holes - 1 := by
  by_cases h : degree S.lower x ≤ -1
  · exact S.remove_lower x hx h
  have hu : degree S.upper x ≤ -1 := by
    obtain ⟨k, hk⟩ := hn
    have := degree_mod_two S.lower x
    have := S.degree_add_le x hx
    omega
  have hh := S.exchange.remove_lower x hx hu
  rw [count_exchange] at hh
  exact hh

private theorem empty_center (S : StarSigning ι) (he : ¬∃ x, S.center x = 1) :
    S.count = 2 * positive S.lower := by
  have hc (x : Vertex ι) : S.center x = -1 :=
    (S.unit x).resolve_left fun hx => he ⟨x, hx⟩
  have hp : positive S.upper = positive S.lower := by
    unfold positive
    simp [S.mixed, hc]
  unfold count
  rw [hp]
  norm_num [holes, hc, two_mul]

end StarSigning

variable [Fintype ι]

/-- Every feasible star signing in even total dimension is dominated by
doubling a fully frustrated signing with no positive matching edges. -/
theorem star_odd_reduce (hn : Odd (Fintype.card ι)) (S : StarSigning ι) :
    ∃ A : Signing ι, Fully A ∧ S.count ≤ 2 * positive A := by
  induction h : S.holes.toNat using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases he : ∃ x, S.center x = 1
    · obtain ⟨x, hx⟩ := he
      obtain ⟨T, hcount, hhole⟩ := S.remove_hole hn x hx
      have ht : T.holes.toNat < m := by
        have := T.holes_nonneg
        omega
      obtain ⟨A, ha, hb⟩ := ih _ ht T rfl
      exact ⟨A, ha, hcount.trans hb⟩
    · exact ⟨S.lower, S.fully_lower, (S.empty_center he).le⟩

/-- Any optimum on the odd-dimensional leaf gives an exact star optimum. -/
theorem star_odd_max (hn : Odd (Fintype.card ι)) {A : Signing ι} (hA : Fully A)
    (hmax : ∀ B : Signing ι, Fully B → positive B ≤ positive A) :
    IsGreatest (Set.range (StarSigning.count (ι := ι))) (2 * positive A) := by
  refine ⟨⟨StarSigning.double hA, StarSigning.count_double hA⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  obtain ⟨B, hB, h⟩ := star_odd_reduce hn S
  have := hmax B hB
  omega

namespace StarSigning

/-! ### Masked energy bounds in arbitrary leaf dimension -/

/-- Indicator of retention, i.e. a negative matching edge. -/
private def keep (S : StarSigning ι) (x : Vertex ι) : ℤ :=
  if S.center x = 1 then 0 else 1

omit [Fintype ι] in
private theorem keep_cases (S : StarSigning ι) (x : Vertex ι) :
    S.keep x = 0 ∨ S.keep x = 1 := by
  unfold keep
  split <;> simp

omit [Fintype ι] in
private theorem keep_sq (S : StarSigning ι) (x : Vertex ι) :
    S.keep x ^ 2 = S.keep x := by
  rcases S.keep_cases x with h | h <;> norm_num [h]

private theorem missing (S : StarSigning ι) :
    (∑ x, (1 - S.keep x)) = S.holes := by
  unfold holes
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold keep
  split <;> norm_num

private theorem mass (S : StarSigning ι) :
    (∑ x, S.keep x) = (2 : ℤ) ^ Fintype.card ι - S.holes := by
  have h := S.missing
  rw [Finset.sum_sub_distrib] at h
  have hcard : (∑ _ : Vertex ι, (1 : ℤ)) = (2 : ℤ) ^ Fintype.card ι := by simp [Vertex]
  rw [hcard] at h
  omega

private def gaps (S : StarSigning ι) (x : Vertex ι) : ℤ :=
  ∑ i, (1 - S.keep (flip i x))

private theorem gaps_nonneg (S : StarSigning ι) (x : Vertex ι) : 0 ≤ S.gaps x :=
  Finset.sum_nonneg fun i _ => by have := S.keep_cases (flip i x); omega

private theorem gaps_total (S : StarSigning ι) :
    (∑ x, S.gaps x) = (Fintype.card ι : ℤ) * S.holes := by
  unfold gaps
  rw [Finset.sum_comm]
  have step (i : ι) : (∑ x, (1 - S.keep (flip i x))) = S.holes :=
    (sum_flip i fun y => 1 - S.keep y).trans S.missing
  simp [step]

omit [Fintype ι] in
/-- The two leaf signs cancel when the two center signs differ.
Internal edges of the holes have both leaf signs negative. -/
private theorem edge_le (S : StarSigning ι) (x : Vertex ι) (i : ι) :
    S.lower.edge x i + S.upper.edge x i ≤
      2 * (S.keep x * (S.lower.edge x i * S.keep (flip i x))) := by
  rw [S.mixed]
  unfold keep
  rcases S.unit x with h | h <;> rcases S.unit (flip i x) with g | g
  · norm_num [h, g, S.clean x i h g]
  · simp [h, g]
  · simp [h, g]
  · simp [h, g, two_mul]

private theorem score_le (S : StarSigning ι) :
    score S.lower + score S.upper ≤ 2 * (∑ x, S.keep x * adj S.lower S.keep x) := by
  unfold score degree adj
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => S.edge_le x i

/-- Either at least one neighbor is a hole or the field has full parity. -/
private theorem gap_or_parity (S : StarSigning ι) (x : Vertex ι) :
    1 ≤ S.gaps x ∨ adj S.lower S.keep x % 2 = (Fintype.card ι : ℤ) % 2 := by
  by_cases all : ∀ i, S.keep (flip i x) = 1
  · right
    simpa [adj, degree, all] using degree_mod_two S.lower x
  left
  push Not at all
  obtain ⟨i, hi⟩ := all
  have h : S.keep (flip i x) = 0 := (S.keep_cases _).resolve_right hi
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ 1 - S.keep (flip j x) := by
    intro j _
    have := S.keep_cases (flip j x)
    omega
  exact le_trans (show 1 ≤ 1 - S.keep (flip i x) by omega)
    (Finset.single_le_sum hnn (Finset.mem_univ i))

/-- The parameter `d` selects the spectral bound (`0`) or its parity
improvement (`1`). Each missing neighbor suffices to pay for the loss
of parity at a retained vertex. -/
private theorem local_bound (S : StarSigning ι) (x : Vertex ι) (r d : ℤ)
    (hd : d = 0 ∨ d = 1 ∧ (Fintype.card ι : ℤ) % 2 ≠ r % 2) :
    2 * r * (S.keep x * adj S.lower S.keep x) ≤
      adj S.lower S.keep x ^ 2 + (r ^ 2 - d) * S.keep x + d * S.gaps x := by
  rcases S.keep_cases x with h | h
  · rw [h]
    have h0 : 0 ≤ d := by omega
    linarith only [sq_nonneg (adj S.lower S.keep x),
      mul_nonneg h0 (S.gaps_nonneg x)]
  rw [h]
  rcases hd with rfl | ⟨rfl, hp⟩
  · linarith only [sq_nonneg (adj S.lower S.keep x - r)]
  rcases S.gap_or_parity x with g | g
  · linarith only [sq_nonneg (adj S.lower S.keep x - r), g]
  have hne : adj S.lower S.keep x ≠ r := fun e => hp (by rw [← g, e])
  have hp' := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have ge : 1 ≤ (adj S.lower S.keep x - r) ^ 2 := by omega
  linarith only [ge, S.gaps_nonneg x]

private theorem masked_bound (S : StarSigning ι) (r d : ℤ)
    (hd : d = 0 ∨ d = 1 ∧ (Fintype.card ι : ℤ) % 2 ≠ r % 2) :
    2 * r * (∑ x, S.keep x * adj S.lower S.keep x) ≤
      ((Fintype.card ι : ℤ) + r ^ 2 - d) * ((2 : ℤ) ^ Fintype.card ι - S.holes) +
        d * Fintype.card ι * S.holes := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => S.local_bound x r d hd
  have e := S.fully_lower.energy S.keep
  simp_rw [S.keep_sq] at e
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, e,
    ← Finset.mul_sum, ← Finset.mul_sum, S.gaps_total, S.mass] at h
  linarith only [h]

/-- Compare directly to a leaf attaining the relevant moment bound.
The estimate works even for adjacent holes. -/
private theorem loss (S : StarSigning ι) (A : Signing ι) (r d : ℤ)
    (hr : 0 < r) (hd : d = 0 ∨ d = 1 ∧ (Fintype.card ι : ℤ) % 2 ≠ r % 2)
    (hm : 2 * r * score A =
      ((Fintype.card ι : ℤ) + r ^ 2 - d) * (2 : ℤ) ^ Fintype.card ι) :
    4 * r * (S.count - 2 * positive A) +
      ((Fintype.card ι : ℤ) + r ^ 2 - d - d * Fintype.card ι - 4 * r) * S.holes ≤ 0 := by
  have h : 4 * (S.count - 2 * positive A) =
      score S.lower + score S.upper - 2 * score A + 4 * S.holes := by
    unfold count
    linarith only [four_positive S.lower, four_positive S.upper, four_positive A]
  linarith only [congrArg (r * ·) h, hm, S.masked_bound r d hd,
    mul_le_mul_of_nonneg_left S.score_le hr.le]

/-- A two-field signing has a positive loss coefficient per hole when
`r ≥ 5`, hence in this case every maximizer is hole-free. -/
theorem two_field_loss (S : StarSigning ι) {r : ℤ} (hr : 0 < r)
    (hp : (Fintype.card ι : ℤ) % 2 ≠ r % 2)
    {A : Signing ι} (hA : Fully A) (ht : Two A r) :
    4 * r * (S.count - 2 * positive A) + (r ^ 2 - 1 - 4 * r) * S.holes ≤ 0 := by
  linarith only [S.loss A r 1 hr (.inr ⟨rfl, hp⟩) (hA.score_eq ht)]

/-- The constant-field spectral estimate includes equality at `r = 2`. -/
theorem constant_loss (S : StarSigning ι) {r : ℤ} (hr : 0 < r)
    (hn : (Fintype.card ι : ℤ) = r ^ 2) {A : Signing ι} (hdeg : ∀ x, degree A x = r) :
    4 * r * (S.count - 2 * positive A) + (2 * r ^ 2 - 4 * r) * S.holes ≤ 0 := by
  have hsc : score A = (2 : ℤ) ^ Fintype.card ι * r := by
    simp [score, hdeg, Vertex]
  have hm : 2 * r * score A =
      ((Fintype.card ι : ℤ) + r ^ 2 - 0) * (2 : ℤ) ^ Fintype.card ι := by
    rw [hsc, hn]
    ring
  have h := S.loss A r 0 hr (.inl rfl) hm
  rw [hn] at h
  linarith only [h]

private theorem le_of_loss (S : StarSigning ι) {r C t : ℤ} (hr : 0 < r)
    (hc : 0 ≤ C) (hl : 4 * r * (S.count - t) + C * S.holes ≤ 0) : S.count ≤ t := by
  have h : 4 * r * S.count ≤ 4 * r * t := by
    linarith only [hl, mul_nonneg hc S.holes_nonneg]
  exact le_of_mul_le_mul_left h (by omega)

end StarSigning

/-- The parity-improved bound is sharp for stars with a two-field leaf
signing and `r ≥ 5`, without a condition on parity of the leaf dimension
other than being opposite to `r`. -/
theorem star_two_max {r : ℤ} (hr : 5 ≤ r) (hp : (Fintype.card ι : ℤ) % 2 ≠ r % 2)
    {A : Signing ι} (hA : Fully A) (ht : Two A r) :
    IsGreatest (Set.range (StarSigning.count (ι := ι))) (2 * positive A) := by
  refine ⟨⟨StarSigning.double hA, StarSigning.count_double hA⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h : 0 < r := by omega
  have hc : 0 ≤ r ^ 2 - 1 - 4 * r := by nlinarith
  exact S.le_of_loss h hc (S.two_field_loss h hp hA ht)

/-- The spectral bound is sharp for stars with a constant-field leaf
signing in square dimension at least four. -/
theorem star_constant_max {r : ℤ} (hr : 2 ≤ r) (hn : (Fintype.card ι : ℤ) = r ^ 2)
    {A : Signing ι} (hA : Fully A) (hdeg : ∀ x, degree A x = r) :
    IsGreatest (Set.range (StarSigning.count (ι := ι))) (2 * positive A) := by
  refine ⟨⟨StarSigning.double hA, StarSigning.count_double hA⟩, ?_⟩
  rintro _ ⟨S, rfl⟩
  have h : 0 < r := by omega
  have hc : 0 ≤ 2 * r ^ 2 - 4 * r := by nlinarith
  exact S.le_of_loss h hc (S.constant_loss h hn hdeg)

end CubeParity
