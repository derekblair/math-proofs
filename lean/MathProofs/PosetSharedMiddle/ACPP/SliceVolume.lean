import MathProofs.PosetSharedMiddle.ACPP.ChainVolume
import MathProofs.PosetSharedMiddle.ACPP.OrderSlice
import MathProofs.PosetSharedMiddle.ACPP.PairSeq

/-!
# The volume of a slice of the order polytope

For distinct `x`, `y` and `0 < c < 1` (`volume_orderSlice`):
`vol(orderSlice c) = e(P) · ∑_{1 ≤ k < |P|} c^{k-1}/(k-1)! · (1-c)^{|P|-k}/(|P|-k)! · a_k`,
where `e(P)` is the number of linear extensions and `a_k = P[f(y) - f(x) = k]` (`pairSeq`).
With `N_k = e(P) a_k`, read through the expansion of `vol((1 - c) K + c L)`
(`orderSlice_minkowski`), this is the identity `N_k = (n - 1)! V(K[n - k], L[k - 1])` of
[KS84, (2.14)] ([vHYZ, Lemma 3.2]), for volumes in the coordinates `P ∖ {y}`. [vHYZ, §3.1]
measures the slices by the Euclidean `(n - 1)`-volume of the hyperplane `t_y - t_x = c`, which
is `√2` times the volume in these coordinates (for `P` two incomparable elements, `N_1 = 1` and
`K` is the diagonal of the unit square); a constant factor does not affect log-concavity.

The proof cuts the slice by the order of the coordinates of `t`. A point whose coordinates are
distinct lies in the cell of exactly one linear extension `L` (`sliceCell`), and the other
points form a null set (`volume_sliceExt_not_injective`). If `f(y) - f(x) = k ≥ 1` in `L`,
the shear `s ↦ s - cellShift(s_x)` (`measurePreserving_shear`) maps the cell of `L` onto the
product of a chain in `(0, c)` of the `k - 1` elements between `x` and `y` and a chain in
`[0, 1 - c]` of the `|P| - k` others except `y` (`sliceCell_eq_preimage`), of volume
`c^{k-1}/(k-1)! · (1-c)^{|P|-k}/(|P|-k)!` (`volume_chainSet`). If `y` precedes `x` in `L`, the
cell is empty.

[KS84] J. Kahn, M. Saks, *Balancing poset extensions*, Order 1 (1984), 113–126.
-/

namespace PosetSharedMiddle

open MeasureTheory Set Finset

variable {β : Type*} [PartialOrder β] [Fintype β] [DecidableEq β] {x y : β}

/-! ### Cells -/

/-- The cell of the linear extension `L` in the slice at `c`: the coordinates of `t` increase
strictly along `L`. -/
def sliceCell (hxy : x ≠ y) (c : ℝ) (L : LinExt β) : Set ({z // z ≠ y} → ℝ) :=
  {s | (∀ z w, L.1 z < L.1 w → sliceExt hxy c s z < sliceExt hxy c s w) ∧
    ∀ z, sliceExt hxy c s z ∈ Icc (0 : ℝ) 1}

theorem sliceCell_subset (hxy : x ≠ y) (c : ℝ) (L : LinExt β) :
    sliceCell hxy c L ⊆ orderSlice hxy c :=
  fun _ hs => ⟨fun z w hzw => (hs.1 z w (L.2 hzw)).le, hs.2⟩

theorem sliceCell_disjoint (hxy : x ≠ y) (c : ℝ) {L L' : LinExt β} (h : L ≠ L') :
    Disjoint (sliceCell hxy c L) (sliceCell hxy c L') := by
  rw [Set.disjoint_left]
  intro s hs hs'
  apply h
  apply Subtype.ext
  apply Equiv.ext
  intro z
  apply Fin.ext
  rw [val_eq_lowerCount L.1 hs.1 z, val_eq_lowerCount L'.1 hs'.1 z]

theorem measurableSet_sliceCell (hxy : x ≠ y) (c : ℝ) (L : LinExt β) :
    MeasurableSet (sliceCell hxy c L) := by
  have hm : ∀ z, Measurable fun s : {z // z ≠ y} → ℝ => sliceExt hxy c s z := fun z =>
    ((continuous_apply z).comp (continuous_sliceExt hxy c)).measurable
  have h1 : MeasurableSet {s : {z // z ≠ y} → ℝ |
      ∀ z w, L.1 z < L.1 w → sliceExt hxy c s z < sliceExt hxy c s w} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z => MeasurableSet.iInter fun w =>
      MeasurableSet.iInter fun _ => measurableSet_lt (hm z) (hm w)
  have h2 : MeasurableSet {s : {z // z ≠ y} → ℝ | ∀ z, sliceExt hxy c s z ∈ Icc (0 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun z => hm z measurableSet_Icc
  exact h1.inter h2

/-- A point of the slice with distinct coordinates lies in the cell of their order. -/
theorem orderSlice_subset_union (hxy : x ≠ y) (c : ℝ) :
    orderSlice hxy c ⊆ (⋃ L : LinExt β, sliceCell hxy c L) ∪
      {s | ¬ Function.Injective (sliceExt hxy c s)} := by
  intro s hs
  by_cases hinj : Function.Injective (sliceExt hxy c s)
  · left
    rw [Set.mem_iUnion]
    refine ⟨⟨lowerCountEquiv hinj, fun z w hzw => ?_⟩,
      fun z w h => (lowerCountEquiv_lt_iff hinj).mp h, hs.2⟩
    exact (lowerCountEquiv_lt_iff hinj).mpr (lt_of_le_of_ne (hs.1 z w hzw) (hinj.ne hzw.ne))
  · exact Or.inr hinj

omit [PartialOrder β] [Fintype β] in
/-- If `t_y = t_w` with `w ≠ y`, then `s_w = s_x + c` with `w ≠ x` (as `c ≠ 0`). -/
theorem exists_eq_add_of_sliceExt_eq (hxy : x ≠ y) {c : ℝ} (hc : c ≠ 0)
    {s : {z // z ≠ y} → ℝ} {w : β} (hw : w ≠ y) (h : sliceExt hxy c s y = sliceExt hxy c s w) :
    s ∈ ⋃ v : {z // z ≠ y}, ⋃ (_ : v ≠ ⟨x, hxy⟩),
      {s : {z // z ≠ y} → ℝ | s v = s ⟨x, hxy⟩ + c} := by
  rw [sliceExt_self, sliceExt_of_ne hxy c s hw] at h
  have hwx : (⟨w, hw⟩ : {z // z ≠ y}) ≠ ⟨x, hxy⟩ := by
    intro hwx
    rw [hwx] at h
    exact hc (by linarith)
  simp only [Set.mem_iUnion]
  exact ⟨⟨w, hw⟩, hwx, h.symm⟩

omit [PartialOrder β] in
/-- The points of the slice with two equal coordinates form a null set. -/
theorem volume_sliceExt_not_injective (hxy : x ≠ y) {c : ℝ} (hc : c ≠ 0) :
    volume {s : {z // z ≠ y} → ℝ | ¬ Function.Injective (sliceExt hxy c s)} = 0 := by
  have hsub : {s : {z // z ≠ y} → ℝ | ¬ Function.Injective (sliceExt hxy c s)} ⊆
      {s | ¬ Function.Injective s} ∪
        ⋃ v : {z // z ≠ y}, ⋃ (_ : v ≠ ⟨x, hxy⟩),
          {s : {z // z ≠ y} → ℝ | s v = s ⟨x, hxy⟩ + c} := by
    intro s hs
    rw [Set.mem_ofPred_eq] at hs
    obtain ⟨z, w, hzw, hne⟩ : ∃ z w, sliceExt hxy c s z = sliceExt hxy c s w ∧ z ≠ w := by
      simpa [Function.Injective] using hs
    by_cases hz : z = y
    · subst hz
      exact Or.inr (exists_eq_add_of_sliceExt_eq hxy hc hne.symm hzw)
    by_cases hw : w = y
    · subst hw
      exact Or.inr (exists_eq_add_of_sliceExt_eq hxy hc hz hzw.symm)
    left
    rw [Set.mem_ofPred_eq]
    intro hinj
    rw [sliceExt_of_ne hxy c s hz, sliceExt_of_ne hxy c s hw] at hzw
    exact hne (congrArg Subtype.val (hinj hzw))
  exact measure_mono_null hsub (measure_union_null volume_not_injective
    (measure_iUnion_null fun v => measure_iUnion_null fun hv => volume_eq_add_eq_zero hv c))

/-- The volume of the slice is the sum of the volumes of the cells. -/
theorem volume_orderSlice_eq_sum (hxy : x ≠ y) {c : ℝ} (hc : c ≠ 0) :
    volume (orderSlice hxy c) = ∑ L : LinExt β, volume (sliceCell hxy c L) := by
  have hU := measure_iUnion (μ := volume) (f := fun L : LinExt β => sliceCell hxy c L)
    (fun L L' h => sliceCell_disjoint hxy c h) (measurableSet_sliceCell hxy c)
  rw [tsum_fintype] at hU
  rw [← hU]
  apply le_antisymm
  · calc volume (orderSlice hxy c)
        ≤ volume ((⋃ L : LinExt β, sliceCell hxy c L) ∪
            {s | ¬ Function.Injective (sliceExt hxy c s)}) :=
          measure_mono (orderSlice_subset_union hxy c)
      _ ≤ volume (⋃ L : LinExt β, sliceCell hxy c L) +
            volume {s | ¬ Function.Injective (sliceExt hxy c s)} := measure_union_le _ _
      _ = volume (⋃ L : LinExt β, sliceCell hxy c L) := by
          rw [volume_sliceExt_not_injective hxy hc, add_zero]
  · exact measure_mono (Set.iUnion_subset fun L => sliceCell_subset hxy c L)

/-! ### The volume of a cell -/

/-- `z` lies strictly between `x` and `y` in `L`. -/
def BetweenIn (L : LinExt β) (x y : β) (z : {z // z ≠ y}) : Prop :=
  (L.1 x : ℕ) < L.1 z.1 ∧ (L.1 z.1 : ℕ) < L.1 y

instance (L : LinExt β) (x y : β) : DecidablePred (BetweenIn L x y) := fun _ => by
  unfold BetweenIn
  infer_instance

/-- The shift of the shear on the cell of `L`: `γ` (the value at `x`) for the elements between
`x` and `y`, `c` for the elements after `y`, `0` for the others. -/
def cellShift (L : LinExt β) (x y : β) (c γ : ℝ) (z : {z // z ≠ y}) : ℝ :=
  if BetweenIn L x y z then γ else if (L.1 y : ℕ) < L.1 z.1 then c else 0

/-- The image of the cell of `L` under the shear: a chain in `(0, c)` of the elements between
`x` and `y`, and a chain in `[0, 1 - c]` of the others. -/
def cellImage (L : LinExt β) (x y : β) (c : ℝ) : Set ({z // z ≠ y} → ℝ) :=
  {u | (fun z : {z // BetweenIn L x y z} => u z) ∈
      chainSet (fun z => (L.1 z.1.1 : ℕ)) (Ioo 0 c) ∧
    (fun z : {z // ¬ BetweenIn L x y z} => u z) ∈
      chainSet (fun z => (L.1 z.1.1 : ℕ)) (Icc 0 (1 - c))}

omit [DecidableEq β] in
theorem LinExt.val_lt_val {L : LinExt β} {z w : β} :
    L.1 z < L.1 w ↔ (L.1 z : ℕ) < L.1 w :=
  Fin.lt_def

omit [DecidableEq β] in
theorem LinExt.eq_of_val_eq {L : LinExt β} {z w : β} (h : (L.1 z : ℕ) = L.1 w) : z = w :=
  L.1.injective (Fin.ext h)

/-- The shear maps the cell of `L` into `cellImage`. -/
theorem shear_mem_cellImage (hxy : x ≠ y) {c : ℝ} {L : LinExt β} (hL : L.Before x y)
    {s : {z // z ≠ y} → ℝ} (hs : s ∈ sliceCell hxy c L) :
    s - cellShift L x y c (s ⟨x, hxy⟩) ∈ cellImage L x y c := by
  obtain ⟨H1, H2⟩ := hs
  have hab : (L.1 x : ℕ) < L.1 y := hL
  have hlt : ∀ z w : β, (L.1 z : ℕ) < L.1 w → sliceExt hxy c s z < sliceExt hxy c s w :=
    fun z w h => H1 z w (LinExt.val_lt_val.mpr h)
  have hle : ∀ z w : β, (L.1 z : ℕ) ≤ L.1 w → sliceExt hxy c s z ≤ sliceExt hxy c s w := by
    intro z w h
    rcases h.lt_or_eq with h | h
    · exact (hlt z w h).le
    · rw [LinExt.eq_of_val_eq h]
  have htI : ∀ z : {z // z ≠ y}, sliceExt hxy c s z = s z := sliceExt_coe hxy c s
  have hty : sliceExt hxy c s y = s ⟨x, hxy⟩ + c := sliceExt_self hxy c s
  have htx : sliceExt hxy c s x = s ⟨x, hxy⟩ := sliceExt_of_ne hxy c s hxy
  have hγ1 : s ⟨x, hxy⟩ + c ≤ 1 := hty ▸ (H2 y).2
  have hne : ∀ z : {z // z ≠ y}, (L.1 z.1 : ℕ) ≠ L.1 y := fun z h => z.2 (LinExt.eq_of_val_eq h)
  -- elements before `x` (or `x` itself)
  have hlow : ∀ z : {z // z ≠ y}, (L.1 z.1 : ℕ) ≤ L.1 x →
      s z ≤ s ⟨x, hxy⟩ ∧ (s - cellShift L x y c (s ⟨x, hxy⟩)) z = s z := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hle z.1 x hz
      rwa [htI, htx] at this
    · have h1 : ¬ BetweenIn L x y z := fun h => absurd h.1 (not_lt.mpr hz)
      have h2 : ¬ (L.1 y : ℕ) < L.1 z.1 := by omega
      simp [cellShift, h1, h2]
  -- elements after `y`
  have hhigh : ∀ z : {z // z ≠ y}, (L.1 y : ℕ) < L.1 z.1 →
      s ⟨x, hxy⟩ + c < s z ∧ (s - cellShift L x y c (s ⟨x, hxy⟩)) z = s z - c := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := hlt y z.1 hz
      rwa [hty, htI] at this
    · have h1 : ¬ BetweenIn L x y z := fun h => absurd h.2 (not_lt.mpr hz.le)
      simp [cellShift, h1, hz]
  have hO : ∀ z : {z // z ≠ y}, ¬ BetweenIn L x y z →
      (L.1 z.1 : ℕ) ≤ L.1 x ∨ (L.1 y : ℕ) < L.1 z.1 := by
    intro z hz
    have := hne z
    unfold BetweenIn at hz
    omega
  refine ⟨⟨fun z w hzw => ?_, fun z => ?_⟩, ⟨fun z w hzw => ?_, fun z => ?_⟩⟩
  · have := hlt z.1.1 w.1.1 hzw
    rw [htI, htI] at this
    simp only [Pi.sub_apply, cellShift, z.2, w.2, ite_true]
    linarith
  · have hx := hlt x z.1.1 z.2.1
    have hy := hlt z.1.1 y z.2.2
    rw [htx, htI] at hx
    rw [htI, hty] at hy
    simp only [Pi.sub_apply, cellShift, z.2, ite_true]
    exact ⟨by linarith, by linarith⟩
  · dsimp only at hzw ⊢
    rcases hO z.1 z.2 with hz | hz <;> rcases hO w.1 w.2 with hw | hw
    · rw [(hlow z.1 hz).2, (hlow w.1 hw).2]
      have := hlt z.1.1 w.1.1 hzw
      rwa [htI, htI] at this
    · rw [(hlow z.1 hz).2, (hhigh w.1 hw).2]
      linarith [(hlow z.1 hz).1, (hhigh w.1 hw).1]
    · exfalso
      have : (L.1 z.1.1 : ℕ) < L.1 w.1.1 := hzw
      omega
    · rw [(hhigh z.1 hz).2, (hhigh w.1 hw).2]
      have := hlt z.1.1 w.1.1 hzw
      rw [htI, htI] at this
      linarith
  · have h0 : 0 ≤ s ⟨x, hxy⟩ := by
      have := (H2 x).1
      rwa [htx] at this
    dsimp only
    rcases hO z.1 z.2 with hz | hz
    · rw [(hlow z.1 hz).2]
      have := (H2 z.1.1).1
      rw [htI] at this
      exact ⟨this, by linarith [(hlow z.1 hz).1]⟩
    · rw [(hhigh z.1 hz).2]
      have := (H2 z.1.1).2
      rw [htI] at this
      exact ⟨by linarith [(hhigh z.1 hz).1], by linarith⟩

/-- A point that the shear maps into `cellImage` lies in the cell of `L`. -/
theorem mem_sliceCell_of_shear (hxy : x ≠ y) {c : ℝ} (hc0 : 0 < c) {L : LinExt β}
    (hL : L.Before x y) {s : {z // z ≠ y} → ℝ}
    (hs : s - cellShift L x y c (s ⟨x, hxy⟩) ∈ cellImage L x y c) : s ∈ sliceCell hxy c L := by
  obtain ⟨⟨M1, M2⟩, ⟨O1, O2⟩⟩ := hs
  have hab : (L.1 x : ℕ) < L.1 y := hL
  set γ := s ⟨x, hxy⟩ with hγ
  set u := s - cellShift L x y c γ with hu
  have hne : ∀ z : {z // z ≠ y}, (L.1 z.1 : ℕ) ≠ L.1 y := fun z h => z.2 (LinExt.eq_of_val_eq h)
  -- the shift on each block
  have hlowShift : ∀ z : {z // z ≠ y}, (L.1 z.1 : ℕ) ≤ L.1 x → s z = u z := by
    intro z hz
    have h1 : ¬ BetweenIn L x y z := fun h => absurd h.1 (not_lt.mpr hz)
    have h2 : ¬ (L.1 y : ℕ) < L.1 z.1 := by omega
    simp [hu, cellShift, h1, h2]
  have hmidShift : ∀ z : {z // z ≠ y}, BetweenIn L x y z → s z = u z + γ := by
    intro z hz
    simp [hu, cellShift, hz]
  have hhighShift : ∀ z : {z // z ≠ y}, (L.1 y : ℕ) < L.1 z.1 → s z = u z + c := by
    intro z hz
    have h1 : ¬ BetweenIn L x y z := fun h => absurd h.2 (not_lt.mpr hz.le)
    simp [hu, cellShift, h1, hz]
  -- `x` is in the low block, with `u x = γ`
  have hxB : ¬ BetweenIn L x y ⟨x, hxy⟩ := fun h => lt_irrefl _ h.1
  have hux : u ⟨x, hxy⟩ = γ := (hlowShift ⟨x, hxy⟩ le_rfl).symm
  have hγ0 : 0 ≤ γ := hux ▸ (O2 ⟨⟨x, hxy⟩, hxB⟩).1
  have hγ1 : γ ≤ 1 - c := hux ▸ (O2 ⟨⟨x, hxy⟩, hxB⟩).2
  -- bounds on each block
  have hlow : ∀ z : {z // z ≠ y}, (L.1 z.1 : ℕ) ≤ L.1 x → 0 ≤ s z ∧ s z ≤ γ := by
    intro z hz
    have hzB : ¬ BetweenIn L x y z := fun h => absurd h.1 (not_lt.mpr hz)
    rw [hlowShift z hz]
    refine ⟨(O2 ⟨z, hzB⟩).1, ?_⟩
    rcases hz.lt_or_eq with hz | hz
    · have := O1 ⟨z, hzB⟩ ⟨⟨x, hxy⟩, hxB⟩ hz
      rw [← hux]
      exact this.le
    · have hzx : z = ⟨x, hxy⟩ := Subtype.ext (LinExt.eq_of_val_eq hz)
      rw [hzx, hux]
  have hmid : ∀ z : {z // z ≠ y}, BetweenIn L x y z → γ < s z ∧ s z < γ + c := by
    intro z hz
    rw [hmidShift z hz]
    have := M2 ⟨z, hz⟩
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hhigh : ∀ z : {z // z ≠ y}, (L.1 y : ℕ) < L.1 z.1 → γ + c < s z ∧ s z ≤ 1 := by
    intro z hz
    have hzB : ¬ BetweenIn L x y z := fun h => absurd h.2 (not_lt.mpr hz.le)
    rw [hhighShift z hz]
    have h1 := O1 ⟨⟨x, hxy⟩, hxB⟩ ⟨z, hzB⟩ (by show (L.1 x : ℕ) < L.1 z.1; omega)
    have h2 := (O2 ⟨z, hzB⟩).2
    dsimp only at h1 h2
    rw [hux] at h1
    exact ⟨by linarith, by linarith⟩
  have hcls : ∀ z : {z // z ≠ y}, (L.1 z.1 : ℕ) ≤ L.1 x ∨ BetweenIn L x y z ∨
      (L.1 y : ℕ) < L.1 z.1 := by
    intro z
    have := hne z
    unfold BetweenIn
    omega
  -- `t` below `y`
  have hbelow : ∀ z : {z // z ≠ y}, (L.1 z.1 : ℕ) < L.1 y → s z < γ + c := by
    intro z hz
    rcases hcls z with h | h | h
    · linarith [(hlow z h).2]
    · exact (hmid z h).2
    · omega
  have hty : sliceExt hxy c s y = γ + c := sliceExt_self hxy c s
  refine ⟨fun z w hzw => ?_, fun z => ?_⟩
  · have hzw : (L.1 z : ℕ) < L.1 w := LinExt.val_lt_val.mp hzw
    by_cases hw : w = y
    · subst hw
      have hz : z ≠ w := fun h => by rw [h] at hzw; exact lt_irrefl _ hzw
      rw [hty, sliceExt_of_ne hxy c s hz]
      exact hbelow ⟨z, hz⟩ hzw
    by_cases hz : z = y
    · subst hz
      rw [hty, sliceExt_of_ne hxy c s hw]
      exact (hhigh ⟨w, hw⟩ hzw).1
    rw [sliceExt_of_ne hxy c s hz, sliceExt_of_ne hxy c s hw]
    rcases hcls ⟨w, hw⟩ with hw' | hw' | hw'
    · -- both before `x`
      have hz' : (L.1 z : ℕ) ≤ L.1 x := by
        have : (L.1 w : ℕ) ≤ L.1 x := hw'
        omega
      have hzB : ¬ BetweenIn L x y ⟨z, hz⟩ := fun h => absurd h.1 (not_lt.mpr hz')
      have hwB : ¬ BetweenIn L x y ⟨w, hw⟩ := fun h => absurd h.1 (not_lt.mpr hw')
      rw [hlowShift ⟨z, hz⟩ hz', hlowShift ⟨w, hw⟩ hw']
      exact O1 ⟨⟨z, hz⟩, hzB⟩ ⟨⟨w, hw⟩, hwB⟩ hzw
    · rcases hcls ⟨z, hz⟩ with hz' | hz' | hz'
      · linarith [(hlow ⟨z, hz⟩ hz').2, (hmid ⟨w, hw⟩ hw').1]
      · rw [hmidShift ⟨z, hz⟩ hz', hmidShift ⟨w, hw⟩ hw']
        have := M1 ⟨⟨z, hz⟩, hz'⟩ ⟨⟨w, hw⟩, hw'⟩ hzw
        linarith
      · exfalso
        have : (L.1 w : ℕ) < L.1 y := hw'.2
        have : (L.1 y : ℕ) < L.1 z := hz'
        omega
    · by_cases hz' : (L.1 y : ℕ) < L.1 z
      · have hzB : ¬ BetweenIn L x y ⟨z, hz⟩ := fun h => absurd h.2 (not_lt.mpr hz'.le)
        have hwB : ¬ BetweenIn L x y ⟨w, hw⟩ := fun h => absurd h.2 (not_lt.mpr hw'.le)
        rw [hhighShift ⟨z, hz⟩ hz', hhighShift ⟨w, hw⟩ hw']
        have := O1 ⟨⟨z, hz⟩, hzB⟩ ⟨⟨w, hw⟩, hwB⟩ hzw
        linarith
      · have hzy : (L.1 z : ℕ) < L.1 y := by
          have := hne ⟨z, hz⟩
          simp only at this
          omega
        linarith [hbelow ⟨z, hz⟩ hzy, (hhigh ⟨w, hw⟩ hw').1]
  · by_cases hz : z = y
    · subst hz
      rw [hty]
      exact ⟨by linarith, by linarith⟩
    rw [sliceExt_of_ne hxy c s hz]
    rcases hcls ⟨z, hz⟩ with h | h | h
    · exact ⟨(hlow _ h).1, by linarith [(hlow _ h).2]⟩
    · exact ⟨by linarith [(hmid _ h).1], by linarith [(hmid _ h).2]⟩
    · exact ⟨by linarith [(hhigh _ h).1], (hhigh _ h).2⟩

/-- The cell of `L` is the preimage of `cellImage` under the shear. -/
theorem sliceCell_eq_preimage (hxy : x ≠ y) {c : ℝ} (hc0 : 0 < c) {L : LinExt β}
    (hL : L.Before x y) :
    sliceCell hxy c L =
      (fun s => s - cellShift L x y c (s ⟨x, hxy⟩)) ⁻¹' cellImage L x y c := by
  ext s
  exact ⟨shear_mem_cellImage hxy hL, mem_sliceCell_of_shear hxy hc0 hL⟩

/-- `c^{k-1}/(k-1)! · (1-c)^{n-k}/(n-k)!`: the volume of a cell with `f(y) - f(x) = k`. -/
noncomputable def sliceCoeff (n k : ℕ) (c : ℝ) : ℝ :=
  c ^ (k - 1) / (k - 1).factorial * ((1 - c) ^ (n - k) / (n - k).factorial)

theorem sliceCoeff_nonneg (n k : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ sliceCoeff n k c := by
  unfold sliceCoeff
  have : 0 ≤ 1 - c := by linarith
  positivity

/-- There are `k - 1` elements between `x` and `y` in `L` when `f(y) - f(x) = k`. -/
theorem card_between (L : LinExt β) {x y : β} :
    Fintype.card {z : {z // z ≠ y} // BetweenIn L x y z} = (L.1 y : ℕ) - L.1 x - 1 := by
  rw [← Fin.card_Ioo, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun z => ⟨L.1 z.1.1, Finset.mem_Ioo.mpr
        ⟨LinExt.val_lt_val.mpr z.2.1, LinExt.val_lt_val.mpr z.2.2⟩⟩
      invFun := fun j => ⟨⟨L.1.symm j.1, fun h =>
          (Finset.mem_Ioo.mp j.2).2.ne (by simpa using congrArg L.1 h)⟩,
        ⟨by simpa using Fin.lt_def.mp (Finset.mem_Ioo.mp j.2).1,
          by simpa using Fin.lt_def.mp (Finset.mem_Ioo.mp j.2).2⟩⟩
      left_inv := fun z => by simp
      right_inv := fun j => by simp }

omit [PartialOrder β] in
theorem card_ne (y : β) : Fintype.card {z // z ≠ y} = Fintype.card β - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- **The volume of a cell**: `c^{k-1}/(k-1)! · (1-c)^{|P|-k}/(|P|-k)!` for
`k = f(y) - f(x) ≥ 1`. -/
theorem volume_sliceCell (hxy : x ≠ y) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {L : LinExt β}
    (hL : L.Before x y) :
    volume (sliceCell hxy c L) =
      ENNReal.ofReal (sliceCoeff (Fintype.card β) ((L.1 y : ℕ) - L.1 x) c) := by
  have hab : (L.1 x : ℕ) < L.1 y := hL
  have hD : Continuous fun γ : ℝ => cellShift L x y c γ := by
    refine continuous_pi fun z => ?_
    unfold cellShift
    split_ifs
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hD0 : ∀ γ, cellShift L x y c γ ⟨x, hxy⟩ = 0 := by
    intro γ
    have h1 : ¬ BetweenIn L x y ⟨x, hxy⟩ := fun h => lt_irrefl _ h.1
    have h2 : ¬ (L.1 y : ℕ) < L.1 x := not_lt.mpr hab.le
    simp [cellShift, h1, h2]
  have hΦ := measurePreserving_shear (⟨x, hxy⟩ : {z // z ≠ y}) hD hD0
  have hinjM : Function.Injective fun z : {z : {z // z ≠ y} // BetweenIn L x y z} =>
      (L.1 z.1.1 : ℕ) :=
    fun z w h => Subtype.ext (Subtype.ext (L.1.injective (Fin.ext h)))
  have hinjO : Function.Injective fun z : {z : {z // z ≠ y} // ¬ BetweenIn L x y z} =>
      (L.1 z.1.1 : ℕ) :=
    fun z w h => Subtype.ext (Subtype.ext (L.1.injective (Fin.ext h)))
  have hTm : MeasurableSet (cellImage L x y c) := by
    have h1 : Measurable fun u : {z // z ≠ y} → ℝ =>
        fun z : {z // BetweenIn L x y z} => u z :=
      (continuous_pi fun z => continuous_apply _).measurable
    have h2 : Measurable fun u : {z // z ≠ y} → ℝ =>
        fun z : {z // ¬ BetweenIn L x y z} => u z :=
      (continuous_pi fun z => continuous_apply _).measurable
    exact (h1 (measurableSet_chainSet _ measurableSet_Ioo)).inter
      (h2 (measurableSet_chainSet _ measurableSet_Icc))
  have hcardM := card_between (x := x) (y := y) L
  have hcardO : Fintype.card {z : {z // z ≠ y} // ¬ BetweenIn L x y z} =
      Fintype.card β - ((L.1 y : ℕ) - L.1 x) := by
    rw [Fintype.card_subtype_compl, hcardM, card_ne]
    have := (L.1 y).isLt
    omega
  rw [sliceCell_eq_preimage hxy hc0 hL, hΦ.measure_preimage hTm.nullMeasurableSet]
  unfold cellImage
  rw [volume_subtype_prod, volume_chainSet hinjM measurableSet_Ioo,
    volume_chainSet hinjO measurableSet_Icc, Real.volume_Ioo, Real.volume_Icc, hcardM, hcardO,
    sub_zero, sub_zero]
  have h1c : 0 ≤ 1 - c := by linarith
  unfold sliceCoeff
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hc0.le,
    ENNReal.ofReal_pow h1c, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The cell of `L` is empty if `y` precedes `x` in `L`. -/
theorem sliceCell_eq_empty (hxy : x ≠ y) {c : ℝ} (hc0 : 0 < c) {L : LinExt β}
    (hL : ¬ L.Before x y) : sliceCell hxy c L = ∅ := by
  ext s
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hs
  have hyx : L.1 y < L.1 x := by
    rcases lt_trichotomy (L.1 x) (L.1 y) with h | h | h
    · exact absurd h hL
    · exact absurd (L.1.injective h) hxy
    · exact h
  have := hs.1 y x hyx
  rw [sliceExt_self, sliceExt_of_ne hxy c s hxy] at this
  linarith

/-! ### The volume of the slice -/

/-- **The volume of a slice** (cf. [KS84, (2.14)], [vHYZ, Lemma 3.2]; see the module docstring):
for distinct `x`, `y` and `0 < c < 1`,
`vol(orderSlice c) = e(P) ∑_{1 ≤ k < |P|} c^{k-1}/(k-1)! · (1-c)^{|P|-k}/(|P|-k)! · a_k`. -/
theorem volume_orderSlice (hxy : x ≠ y) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume (orderSlice hxy c) =
      ENNReal.ofReal ((Nat.card (LinExt β) : ℝ) *
        ∑ k ∈ Ico 1 (Fintype.card β), sliceCoeff (Fintype.card β) k c * pairSeq x y k) := by
  have hcell : ∀ L : LinExt β, volume (sliceCell hxy c L) =
      ENNReal.ofReal (ind (fun L : LinExt β => L.Before x y) L *
        sliceCoeff (Fintype.card β) ((L.1 y : ℕ) - L.1 x) c) := by
    intro L
    by_cases hL : L.Before x y
    · rw [ind_of hL, one_mul, volume_sliceCell hxy hc0 hc1 hL]
    · rw [ind_of_not hL, zero_mul, ENNReal.ofReal_zero, sliceCell_eq_empty hxy hc0 hL,
        measure_empty]
  rw [volume_orderSlice_eq_sum hxy hc0.ne', Finset.sum_congr rfl fun L _ => hcell L,
    ← ENNReal.ofReal_sum_of_nonneg fun L _ =>
      mul_nonneg (ind_nonneg _ _) (sliceCoeff_nonneg _ _ hc0.le hc1.le)]
  congr 1
  have hsum : ∀ k, ∑ L : LinExt β, ind (fun L : LinExt β => (L.1 y : ℕ) = L.1 x + k) L =
      (Nat.card (LinExt β) : ℝ) * pairSeq x y k := by
    intro k
    have h := expect_ind (fun L : LinExt β => (L.1 y : ℕ) = L.1 x + k)
    unfold expect at h
    rw [pairSeq, ← h, mul_div_cancel₀ _ card_linExt_pos_real.ne']
  rw [Finset.sum_congr rfl fun L _ =>
    (sum_mul_ind_pairSeq L x y fun k => sliceCoeff (Fintype.card β) k c).symm,
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, hsum]
  ring

end PosetSharedMiddle
