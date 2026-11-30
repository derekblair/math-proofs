import IntervalEndpointSeparator

namespace IntervalCanonicalThreshold

open IntervalEndpointSeparator Finset
open scoped BigOperators

variable {P : Type*} [PartialOrder P]

/-- Finite, twin-free canonical interval coordinate data. The local
threshold argument needs no additional representation theorem. -/
structure Canonical (P : Type*) [LT P] extends Representation P where
  magnitude : ℕ
  left_pos : ∀ x, 1 ≤ left x
  right_top : ∀ x, right x ≤ magnitude
  left_surj : ∀ i, 1 ≤ i → i ≤ magnitude → ∃ x, left x = i
  right_surj : ∀ i, 1 ≤ i → i ≤ magnitude → ∃ x, right x = i
  unique_type : ∀ {x y}, left x = left y → right x = right y → x = y

variable (D : Canonical P)

/-- A hypothesis stated only in terms of coordinates. Canonicity makes
this exactly “neither minimal nor maximal”. -/
def IsMiddle (x : P) := 1 < D.left x ∧ D.right x < D.magnitude

theorem middle_iff (x : P) :
    IsMiddle D x ↔ (∃ u, u < x) ∧ (∃ v, x < v) := by
  constructor
  · rintro ⟨hleft,hright⟩
    have ht := D.right_top x
    have hv := D.valid x
    obtain ⟨u,hu⟩ := D.right_surj (D.left x-1) (by omega) (by omega)
    obtain ⟨v,hv'⟩ := D.left_surj (D.right x+1) (by omega) (by omega)
    exact ⟨⟨u,D.toRepresentation.lt_iff.mpr (by omega)⟩,⟨v,D.toRepresentation.lt_iff.mpr (by omega)⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have hu := D.toRepresentation.lt_iff.1 hu
    have hv := D.toRepresentation.lt_iff.1 hv
    have huv := D.valid u
    have hvv := D.valid v
    have hup := D.left_pos u
    have hvt := D.right_top v
    exact ⟨by omega, by omega⟩

/-- Reflection of endpoint coordinates realizes the dual canonical order. -/
def dual : Canonical Pᵒᵈ where
  left x := D.magnitude+1 - D.right (OrderDual.ofDual x)
  right x := D.magnitude+1 - D.left (OrderDual.ofDual x)
  valid x := by
    have hv := D.valid (OrderDual.ofDual x)
    omega
  lt_iff {x y} := by
    change OrderDual.ofDual y < OrderDual.ofDual x ↔
      D.magnitude+1-D.left (OrderDual.ofDual x) <
        D.magnitude+1-D.right (OrderDual.ofDual y)
    rw [D.toRepresentation.lt_iff]
    have hp := D.left_pos (OrderDual.ofDual x)
    have ht := D.right_top (OrderDual.ofDual y)
    have hv := D.valid (OrderDual.ofDual x)
    have ht' := D.right_top (OrderDual.ofDual x)
    omega
  magnitude := D.magnitude
  left_pos x := by
    have ht := D.right_top (OrderDual.ofDual x)
    omega
  right_top x := by
    have hp := D.left_pos (OrderDual.ofDual x)
    omega
  left_surj i hp ht := by
    obtain ⟨x,hx⟩ := D.right_surj (D.magnitude+1-i) (by omega) (by omega)
    exact ⟨OrderDual.toDual x, by change D.magnitude+1-D.right x=i; omega⟩
  right_surj i hp ht := by
    obtain ⟨x,hx⟩ := D.left_surj (D.magnitude+1-i) (by omega) (by omega)
    exact ⟨OrderDual.toDual x, by change D.magnitude+1-D.left x=i; omega⟩
  unique_type {x y} hx hy := by
    change D.magnitude+1-D.right (OrderDual.ofDual x) =
      D.magnitude+1-D.right (OrderDual.ofDual y) at hx
    change D.magnitude+1-D.left (OrderDual.ofDual x) =
      D.magnitude+1-D.left (OrderDual.ofDual y) at hy
    have hvx := D.valid (OrderDual.ofDual x)
    have hvy := D.valid (OrderDual.ofDual y)
    have htx := D.right_top (OrderDual.ofDual x)
    have hty := D.right_top (OrderDual.ofDual y)
    exact congrArg OrderDual.toDual (D.unique_type (x:=OrderDual.ofDual x)
      (y:=OrderDual.ofDual y) (by omega) (by omega))

theorem dual_middle_iff (x : P) :
    IsMiddle (dual D) (OrderDual.toDual x) ↔ IsMiddle D x := by
  unfold IsMiddle
  change (1 < D.magnitude+1-D.right x ∧ D.magnitude+1-D.left x < D.magnitude) ↔
    (1 < D.left x ∧ D.right x < D.magnitude)
  have ht := D.right_top x
  have hv := D.valid x
  omega

section Finite

variable [Fintype P] [DecidableEq P]

noncomputable def middles : Finset P :=
  Finset.univ.filter (fun x => 1 < D.left x ∧ D.right x < D.magnitude)

omit [DecidableEq P] in
@[simp] theorem mem_middles {x : P} : x ∈ middles D ↔ IsMiddle D x := by
  simp [middles, IsMiddle]

def noBalanced : Prop := ¬∃ x y : P, x ≠ y ∧ ¬x < y ∧ ¬y < x ∧
  (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2

omit [Fintype P] [DecidableEq P] in
/-- A half-open interval of possible starting indices lies strictly
beyond every middle left endpoint. Every interval starting at one of
those indices is maximal, and it is unique by twin-freeness. -/
theorem unique_max_start (a i : ℕ) (ha : 1 ≤ a) (hi : a < i)
    (ht : i ≤ D.magnitude) (hbound : ∀ x, IsMiddle D x → D.left x ≤ a) :
    ∃! x, D.left x = i := by
  obtain ⟨u,hu⟩ := D.left_surj i (by omega) ht
  have hmax (x : P) (hx : D.left x = i) : D.right x = D.magnitude := by
    have ht' := D.right_top x
    by_contra! hne
    have hm : IsMiddle D x := ⟨by omega, by omega⟩
    have := hbound x hm
    omega
  exact ⟨u,hu,fun x hx => D.unique_type (hx.trans hu.symm) ((hmax x hx).trans (hmax u hu).symm)⟩

omit [Fintype P] [DecidableEq P] in
private theorem max_ends (a i : ℕ) (ha : 1 ≤ a) (hi : a < i)
    (hbound : ∀ x, IsMiddle D x → D.left x ≤ a) {x : P} (hx : D.left x = i) :
    D.right x = D.magnitude := by
  have ht := D.right_top x
  by_contra! hn
  have := hbound x ⟨by omega, by omega⟩
  omega

def bandMins (a : ℕ) : Finset ℕ :=
  (Ico (a+1) D.magnitude).filter (fun i => ∃ x : P, D.left x = 1 ∧ D.right x = i)

theorem right_band_bound (a : ℕ) (ha : 1 ≤ a)
    (hbound : ∀ x, IsMiddle D x → D.left x ≤ a)
    (hn : noBalanced (P:=P)) :
    3*(D.magnitude-a-1) ≤ 2*(middles D).card+1 := by
  classical
  let band := Ico (a+1) D.magnitude
  let mins := bandMins D a
  let nxt := mins.image (fun i => i+1)
  have hmins_sub : mins ⊆ band := filter_subset _ _
  have hsame : nxt.card = mins.card :=
    card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have hdisj : Disjoint mins nxt := by
    rw [Finset.disjoint_left]
    intro i hi hinc
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hinc
    obtain ⟨x,hxl,hxr⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨y,hyl,hyr⟩ := (Finset.mem_filter.mp hi).2
    have hgap : D.right x+1=D.right y := by omega
    have hip := Finset.mem_Ico.mp (hmins_sub hi)
    obtain ⟨w,hw,hunique⟩ := unique_max_start D a i ha (by omega) (by omega) hbound
    have sep := upper_of_endpoint D.toRepresentation (hxl.trans hyl.symm) hgap
      (hw.trans hyr.symm) (fun z hz => hunique z (hz.trans hyr))
    have hprob := upper_probability D.toRepresentation (hxl.trans hyl.symm) hgap
      (hw.trans hyr.symm) (fun z hz => hunique z (hz.trans hyr))
    exact hn ⟨x,y,sep.xy,sep.not_xy,sep.not_yx,hprob⟩
  have hunion : mins ∪ nxt ⊆ Ico (a+1) (D.magnitude+1) := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨_,_⟩ := Finset.mem_Ico.mp (hmins_sub h)
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_,_⟩ := Finset.mem_Ico.mp (hmins_sub hj)
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  have hA : 2*mins.card ≤ band.card+1 := by
    have hs := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hsame, Nat.card_Ico] at hs
    have hb : band.card = D.magnitude-(a+1) := Nat.card_Ico _ _
    omega
  let ends (i : ℕ) : Finset P := Finset.univ.filter (fun x => D.right x=i)
  let endsMin (i : ℕ) : Finset P :=
    Finset.univ.filter (fun x => D.left x = 1 ∧ D.right x=i)
  let endsMid (i : ℕ) : Finset P := (middles D).filter (fun x => D.right x=i)
  have hEnds (i : ℕ) (hi : i ∈ band) : 2 ≤ (ends i).card := by
    have hip := Finset.mem_Ico.mp hi
    obtain ⟨x,hx,hxu⟩ := unique_max_start D a i ha (by omega) (by omega) hbound
    obtain ⟨y,hy,hyu⟩ := unique_max_start D a (i+1) ha (by omega) (by omega) hbound
    have hright : D.right x = D.right y :=
      (max_ends D a i ha (by omega) hbound hx).trans (max_ends D a (i+1) ha (by omega) hbound hy).symm
    have hgap : D.left x+1=D.left y := by omega
    obtain ⟨v,hv⟩ := D.right_surj i (by omega) (by omega)
    have hpos : 0 < (ends i).card :=
      card_pos.mpr ⟨v, by simp [ends,hv]⟩
    by_contra! hf
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp (show (ends i).card=1 by omega)
    have hfinish : D.right w = i := by
      have hwmem : w ∈ ends i := by simp [hw]
      simpa [ends] using hwmem
    have huniq (z : P) (hz : D.right z=i) : z=w := by
      have hzmem : z ∈ ends i := by simp [ends,hz]
      simpa [hw] using hzmem
    have sep := lower_of_endpoint D.toRepresentation hright hgap
      (hfinish.trans hx.symm) (fun z hz => huniq z (hz.trans hx))
    have hprob := lower_probability D.toRepresentation hright hgap
      (hfinish.trans hx.symm) (fun z hz => huniq z (hz.trans hx))
    exact hn ⟨x,y,sep.xy.symm,sep.not_xy,sep.not_yx,hprob⟩
  have hsplit (i : ℕ) (hi : i ∈ band) : (ends i).card = (endsMin i).card + (endsMid i).card := by
    have hit : i < D.magnitude := (Finset.mem_Ico.mp hi).2
    have hu : ends i = endsMin i ∪ endsMid i := by
      ext x
      simp only [ends, endsMin, endsMid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_middles, IsMiddle]
      have hp := D.left_pos x
      omega
    rw [hu, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hmin hmid
    simp only [endsMin, endsMid, Finset.mem_filter, Finset.mem_univ, true_and, mem_middles,
      IsMiddle] at hmin hmid
    omega
  have hMin (i : ℕ) (hi : i ∈ band) :
      (endsMin i).card = if i ∈ mins then 1 else 0 := by
    have hle : (endsMin i).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [endsMin, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact D.unique_type (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)
    by_cases h : i ∈ mins
    · obtain ⟨w,hw₁,hw₂⟩ := (Finset.mem_filter.mp h).2
      have hp : 0 < (endsMin i).card := Finset.card_pos.mpr ⟨w,by simp [endsMin, hw₁, hw₂]⟩
      simp only [ite_eq_left h]
      omega
    · have hc : (endsMin i).card = 0 := by
        rw [Finset.card_eq_zero]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact h (Finset.mem_filter.mpr ⟨hi,⟨w,by simpa [endsMin] using hw⟩⟩)
      simp [h,hc]
  have hA' : ∑ i ∈ band, (endsMin i).card = mins.card := by
    calc
      _ = ∑ i ∈ band, if i ∈ mins then 1 else (0 : ℕ) :=
        Finset.sum_congr rfl hMin
      _ = mins.card := by
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        congr 1
        ext i
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h => ⟨hmins_sub h,h⟩⟩
  have hB : ∑ i ∈ band, (endsMid i).card ≤ (middles D).card := by
    rw [show ∑ i ∈ band, (endsMid i).card =
      ((middles D).filter fun x => D.right x ∈ band).card from
        Finset.sum_card_fiberwise_eq_card_filter (middles D) band D.right]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hall : 2*band.card ≤ mins.card + (middles D).card := by
    calc
      _ = ∑ _ ∈ band, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ band, ((endsMin i).card + (endsMid i).card) :=
        Finset.sum_le_sum fun i hi => (hsplit i hi) ▸ hEnds i hi
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, hA']
        exact Nat.add_le_add_left hB _
  have hb : band.card = D.magnitude-(a+1) := Nat.card_Ico _ _
  omega

omit [DecidableEq P] in
theorem dual_middles_card : (middles (dual D)).card = (middles D).card := by
  suffices h : middles (dual D) = middles D from congrArg Finset.card h
  ext x
  exact (mem_middles (dual D)).trans ((dual_middle_iff D (OrderDual.ofDual x)).trans
    (mem_middles D).symm)

omit [DecidableEq P] in
theorem noBalanced_dual (hn : noBalanced (P:=P)) : noBalanced (P:=Pᵒᵈ) := by
  rintro ⟨x,y,hxy,hnotxy,hnotyx,hp⟩
  apply hn
  refine ⟨OrderDual.ofDual y,OrderDual.ofDual x,hxy.symm,hnotxy,hnotyx,?_⟩
  rw [beforeProbability_dual]
  exact hp

/-- The independent bound for the other side, by actual endpoint and rank reversal. -/
theorem left_band_bound (b : ℕ) (hb : b ≤ D.magnitude)
    (hbound : ∀ x, IsMiddle D x → b ≤ D.right x)
    (hn : noBalanced (P:=P)) :
    3*(b-2) ≤ 2*(middles D).card+1 := by
  have h' := right_band_bound (dual D) (D.magnitude+1-b) (by omega)
    (fun x hx => by
      have h := hbound (OrderDual.ofDual x) ((dual_middle_iff D (OrderDual.ofDual x)).1 hx)
      change D.magnitude+1-D.right (OrderDual.ofDual x) ≤ D.magnitude+1-b
      omega) (noBalanced_dual hn)
  rw [dual_middles_card] at h'
  change 3*(D.magnitude-(D.magnitude+1-b)-1) ≤ 2*(middles D).card+1 at h'
  omega

/-- Sharp conditional balance threshold from the two independent bands.
It does not assume that the bands' endpoints overlap, or even height three. -/
theorem improved_balance (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ D.magnitude)
    (hleft : ∀ x, IsMiddle D x → D.left x ≤ a)
    (hright : ∀ x, IsMiddle D x → b ≤ D.right x)
    (hsize : 2*((2*(middles D).card+1)/3)+3 < D.magnitude+b-a) :
    ∃ x y : P, x ≠ y ∧ ¬x < y ∧ ¬y < x ∧
      (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2 := by
  by_contra h
  have hn : noBalanced (P:=P) := h
  have hR := right_band_bound D a ha hleft hn
  have hL := left_band_bound D b hb hright hn
  have hr : D.magnitude-a-1 ≤ (2*(middles D).card+1)/3 :=
    (Nat.le_div_iff_mul_le (by decide : 0<3)).2 (by omega)
  have hl : b-2 ≤ (2*(middles D).card+1)/3 :=
    (Nat.le_div_iff_mul_le (by decide : 0<3)).2 (by omega)
  omega

/-- A common point between the extremal middle endpoints gives the
simpler magnitude-only threshold. -/
theorem improved_balance_common_point (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ D.magnitude)
    (hab : a ≤ b)
    (hleft : ∀ x, IsMiddle D x → D.left x ≤ a)
    (hright : ∀ x, IsMiddle D x → b ≤ D.right x)
    (hsize : 2*((2*(middles D).card+1)/3)+4 ≤ D.magnitude) :
    ∃ x y : P, x ≠ y ∧ ¬x < y ∧ ¬y < x ∧
      (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2 :=
  improved_balance D a b ha hb hleft hright (by omega)

omit [DecidableEq P] in
/-- Extrema are achieved by actual middle labels when there is a
three-element strict chain. This step does not need a height upper bound. -/
theorem middle_extrema (h3 : ∃ u x v : P, u < x ∧ x < v) :
    ∃ l r : P, IsMiddle D l ∧ IsMiddle D r ∧
      (∀ x, IsMiddle D x → D.left x ≤ D.left l) ∧
      (∀ x, IsMiddle D x → D.right r ≤ D.right x) := by
  obtain ⟨u,x,v,hux,hxv⟩ := h3
  have hn : (middles D).Nonempty := ⟨x,(mem_middles D).2
    ((middle_iff D x).2 ⟨⟨u,hux⟩,⟨v,hxv⟩⟩)⟩
  obtain ⟨l,hl,hl'⟩ := Finset.exists_max_image (middles D) D.left hn
  obtain ⟨r,hr,hr'⟩ := Finset.exists_min_image (middles D) D.right hn
  exact ⟨l,r,(mem_middles D).1 hl,(mem_middles D).1 hr,
    fun x hx => hl' x ((mem_middles D).2 hx),
    fun x hx => hr' x ((mem_middles D).2 hx)⟩

omit [Fintype P] [DecidableEq P] in
/-- If there is no four-element strict chain, every middle left
endpoint is at most every middle right endpoint. -/
theorem middle_cross_endpoints
    (h4 : ¬∃ u x y v : P, u < x ∧ x < y ∧ y < v)
    {l r : P} (hl : IsMiddle D l) (hr : IsMiddle D r) :
    D.left l ≤ D.right r := by
  by_contra! h
  obtain ⟨u,hu⟩ := ((middle_iff D r).1 hr).1
  obtain ⟨v,hv⟩ := ((middle_iff D l).1 hl).2
  exact h4 ⟨u,r,l,v,hu,D.toRepresentation.lt_iff.2 h,hv⟩

/-- End-to-end magnitude criterion for height exactly three, starting from
twin-free canonical coordinate data and strict-chain definitions of height.
No extremal endpoints or common point need to be supplied by the caller. -/
theorem improved_balance_height_three
    (h3 : ∃ u x v : P, u < x ∧ x < v)
    (h4 : ¬∃ u x y v : P, u < x ∧ x < y ∧ y < v)
    (hsize : 2*((2*(middles D).card+1)/3)+4 ≤ D.magnitude) :
    ∃ x y : P, x ≠ y ∧ ¬x < y ∧ ¬y < x ∧
      (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2 := by
  obtain ⟨l,r,hl,hr,hleft,hright⟩ := middle_extrema D h3
  exact improved_balance_common_point D (D.left l) (D.right r) (D.left_pos l)
    (D.right_top r) (middle_cross_endpoints D h4 hl hr) hleft hright hsize

end Finite
#print axioms middle_iff
#print axioms dual_middle_iff
#print axioms right_band_bound
#print axioms left_band_bound
#print axioms improved_balance
#print axioms improved_balance_common_point
#print axioms middle_extrema
#print axioms middle_cross_endpoints
#print axioms improved_balance_height_three
end IntervalCanonicalThreshold
