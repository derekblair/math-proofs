import IntervalCanonicalThreshold

namespace IntervalCanonicalization

open IntervalEndpointSeparator IntervalCanonicalThreshold PosetSeparatorSwap Finset

/-- Raw endpoints may live in any linear order, including the reals.
Only their relative order enters the finite canonicalization. -/
structure RawRepresentation (P Endpoint : Type*) [LT P] [LinearOrder Endpoint] where
  left : P → Endpoint
  right : P → Endpoint
  valid : ∀ x, left x ≤ right x
  lt_iff : ∀ {x y}, x < y ↔ right x < left y

variable {P Endpoint : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
  [LinearOrder Endpoint] (R : RawRepresentation P Endpoint)

/-- Nat-valued realizations are one special case of raw input. -/
def RawRepresentation.ofNat (D : Representation P) : RawRepresentation P ℕ where
  left := D.left
  right := D.right
  valid := D.valid
  lt_iff := D.lt_iff

/-- Strict predecessors, computed from the original coordinates. -/
def predecessors (x : P) : Finset P :=
  Finset.univ.filter fun u => R.right u < R.left x

omit [DecidableEq P] in
@[simp] theorem mem_predecessors (u x : P) :
    u ∈ predecessors R x ↔ u < x := by
  simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and, R.lt_iff]

omit [DecidableEq P] in
theorem predecessors_mono_ends {x y : P} (h : R.left x ≤ R.left y) :
    predecessors R x ⊆ predecessors R y := by
  intro u hu
  simp only [predecessors, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact hu.trans_le h

omit [DecidableEq P] in
theorem predecessors_nested (x y : P) :
    predecessors R x ⊆ predecessors R y ∨ predecessors R y ⊆ predecessors R x :=
  (le_total (R.left x) (R.left y)).imp
    (predecessors_mono_ends R) (predecessors_mono_ends R)

omit [DecidableEq P] in
theorem predecessors_eq_of_card_eq {x y : P}
    (h : (predecessors R x).card = (predecessors R y).card) :
    predecessors R x = predecessors R y := by
  rcases predecessors_nested R x y with hxy | hyx
  · exact Finset.eq_of_subset_of_card_le hxy h.ge
  · exact (Finset.eq_of_subset_of_card_le hyx h.le).symm

omit [DecidableEq P] in
theorem card_lt_of_mem_notMem {u x y : P}
    (hy : u ∈ predecessors R y) (hx : u ∉ predecessors R x) :
    (predecessors R x).card < (predecessors R y).card := by
  rcases predecessors_nested R x y with hxy | hyx
  · apply lt_of_le_of_ne (Finset.card_le_card hxy)
    intro h
    exact hx (predecessors_eq_of_card_eq R h ▸ hy)
  · exact (hx (hyx hy)).elim

/-- The distinct predecessor cardinalities, one per predecessor set. -/
def indexSet : Finset ℕ := Finset.univ.image fun x => (predecessors R x).card

def magnitude : ℕ := (indexSet R).card

def key (x : P) : ↥(indexSet R) :=
  ⟨(predecessors R x).card, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

def indexOrder : Fin (magnitude R) ≃o ↥(indexSet R) :=
  (indexSet R).orderIsoOfFin rfl

def left (x : P) : ℕ := ((indexOrder R).symm (key R x)).val+1

omit [DecidableEq P] in
theorem left_pos (x : P) : 1 ≤ left R x := Nat.succ_le_succ (Nat.zero_le _)

omit [DecidableEq P] in
theorem left_top (x : P) : left R x ≤ magnitude R :=
  ((indexOrder R).symm (key R x)).isLt

omit [DecidableEq P] in
theorem left_lt_iff (x y : P) :
    left R x < left R y ↔ (predecessors R x).card < (predecessors R y).card := by
  unfold left
  rw [Nat.add_lt_add_iff_right]
  exact (indexOrder R).symm.lt_iff_lt

omit [DecidableEq P] in
theorem left_eq_pred_eq {x y : P} (h : left R x = left R y) :
    predecessors R x = predecessors R y := by
  apply predecessors_eq_of_card_eq R
  have h' : (indexOrder R).symm (key R x) = (indexOrder R).symm (key R y) :=
    Fin.ext (Nat.add_right_cancel h)
  exact congrArg Subtype.val ((indexOrder R).symm.injective h')

omit [DecidableEq P] in
theorem left_surj (i : ℕ) (hp : 1 ≤ i) (ht : i ≤ magnitude R) :
    ∃ x, left R x = i := by
  let k : Fin (magnitude R) := ⟨i-1,by omega⟩
  obtain ⟨x,_,hx⟩ := Finset.mem_image.mp ((indexOrder R) k).property
  have hk : key R x = (indexOrder R) k := Subtype.ext hx
  refine ⟨x,?_⟩
  unfold left
  rw [hk, OrderIso.symm_apply_apply]
  change i-1+1=i
  omega

def notAbove (x : P) : Finset P :=
  Finset.univ.filter fun y => ¬R.right x < R.left y

omit [DecidableEq P] in
@[simp] theorem mem_notAbove (x y : P) : y ∈ notAbove R x ↔ ¬x < y := by
  simp only [notAbove, Finset.mem_filter, Finset.mem_univ, true_and, R.lt_iff]

/-- Last left type whose labels are not strict successors of x. -/
def right (x : P) : ℕ := (notAbove R x).sup (left R)

omit [DecidableEq P] in
theorem right_top (x : P) : right R x ≤ magnitude R :=
  Finset.sup_le fun y _ => left_top R y

omit [DecidableEq P] in
theorem left_le_right (x : P) : left R x ≤ right R x :=
  Finset.le_sup (f := left R) ((mem_notAbove R x x).2 (lt_irrefl x))

omit [DecidableEq P] in
theorem lt_iff (x y : P) : x < y ↔ right R x < left R y := by
  constructor
  · intro h
    unfold right
    have hpos := left_pos R y
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : left R y ≠ 0)
    rw [hl, Nat.lt_succ_iff]
    apply Finset.sup_le
    intro z hz
    have hlt : left R z < left R y :=
      (left_lt_iff R z y).2 (card_lt_of_mem_notMem R
        ((mem_predecessors R x y).2 h)
        (fun he => ((mem_notAbove R x z).1 hz) ((mem_predecessors R x z).1 he)))
    omega
  · intro h
    by_contra hn
    have hle : left R y ≤ right R x :=
      Finset.le_sup (f := left R) ((mem_notAbove R x y).2 hn)
    omega

omit [DecidableEq P] in
theorem right_surj (i : ℕ) (hp : 1 ≤ i) (ht : i ≤ magnitude R) :
    ∃ x, right R x = i := by
  obtain ⟨y,hy⟩ := left_surj R i hp ht
  by_cases htop : i = magnitude R
  · exact ⟨y, le_antisymm (htop ▸ right_top R y) (hy ▸ left_le_right R y)⟩
  have hnext : i+1 ≤ magnitude R := by omega
  obtain ⟨z,hz⟩ := left_surj R (i+1) (by omega) hnext
  have hcard := (left_lt_iff R y z).1 (by omega)
  obtain ⟨x,hxz,hxy⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hxz' := (lt_iff R x z).1 ((mem_predecessors R x z).1 hxz)
  have hxy' : ¬right R x < left R y := fun h => hxy
    ((mem_predecessors R x y).2 ((lt_iff R x y).2 h))
  exact ⟨x, by omega⟩

/-- Canonical coordinates exist for every finite realization, including twins. -/
def representation : Representation P where
  left := left R
  right := right R
  valid := left_le_right R
  lt_iff := lt_iff R _ _

/-- Distinct labels with equal strict lower and upper sets are twins. -/
def TwinFree : Prop :=
  ∀ ⦃x y : P⦄, (∀ u, u < x ↔ u < y) → (∀ v, x < v ↔ y < v) → x = y

/-- In the twin-free case this gives exactly the input needed by the
end-to-end height-three threshold. -/
def canonical (h : TwinFree (P:=P)) : Canonical P where
  toRepresentation := representation R
  magnitude := magnitude R
  left_pos := left_pos R
  right_top := right_top R
  left_surj := left_surj R
  right_surj := right_surj R
  unique_type {x y} hl hr := by
    apply h
    · intro u
      rw [← mem_predecessors R u x, ← mem_predecessors R u y, left_eq_pred_eq R hl]
    · intro v
      rw [lt_iff R x v, lt_iff R y v]
      change right R x = right R y at hr
      rw [hr]

/-- The magnitude is intrinsic: it is the number of distinct strict
predecessor sets, not the number of labels or the old endpoint count. -/
theorem magnitude_eq_distinct_predecessors :
    magnitude R = (Finset.univ.image (predecessors R)).card := by
  unfold magnitude indexSet
  change (Finset.univ.image (Finset.card ∘ predecessors R)).card = _
  rw [← Finset.image_image]
  apply Finset.card_image_of_injOn
  intro s hs t ht h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
  exact predecessors_eq_of_card_eq R h

section Twins

variable {x y : P} (hxy : x ≠ y)
  (hl : ∀ u, u < x ↔ u < y) (hr : ∀ v, x < v ↔ y < v)

omit [Fintype P] [DecidableEq P] in
include hl in
theorem twins_incomparable : ¬ x < y ∧ ¬ y < x :=
  ⟨fun h => (lt_irrefl x) ((hl x).2 h), fun h => (lt_irrefl y) ((hl y).1 h)⟩

/-- True twins give an exact swap bijection between the two relative orders. -/
def twinSwap :
    {e : Ranking P // e.rank y < e.rank x} ≃
      {e : Ranking P // e.rank x < e.rank y} where
  toFun e :=
    let f := swapForward e.1 y x hxy.symm (twins_incomparable hl).2
      (twins_incomparable hl).1 e.2
      (fun {_} h => e.1.respects ((hr _).2 h))
      (fun {_} h => e.1.respects ((hl _).1 h))
    ⟨f, by simpa [f] using e.2⟩
  invFun e :=
    let f := swapForward e.1 x y hxy (twins_incomparable hl).1
      (twins_incomparable hl).2 e.2
      (fun {_} h => e.1.respects ((hr _).1 h))
      (fun {_} h => e.1.respects ((hl _).2 h))
    ⟨f, by simpa [f] using e.2⟩
  left_inv e := by
    apply Subtype.ext
    apply Ranking.ext_rank
    intro z
    simp [Equiv.swap_comm x y, Equiv.swap_apply_self]
  right_inv e := by
    apply Subtype.ext
    apply Ranking.ext_rank
    intro z
    simp [Equiv.swap_comm x y, Equiv.swap_apply_self]

include hxy hl hr in
theorem twin_probability : beforeProbability y x = (1/2 : ℚ) := by
  let p := fun e : Ranking P => e.rank y < e.rank x
  let e : {e : Ranking P // ¬p e} ≃ {e : Ranking P // e.rank x < e.rank y} :=
    { toFun := fun a => ⟨a.1, lt_of_le_of_ne (le_of_not_gt a.2)
        (fun he => hxy (a.1.rank.injective he))⟩
      invFun := fun a => ⟨a.1, not_lt_of_gt a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum, Nat.card_congr e, ← Nat.card_congr (twinSwap hxy hl hr)] at hcard
  have := PosetSeparatorSwap.Separator.ranking_nonempty (P:=P)
  have hpos : (0:ℚ) < Nat.card (Ranking P) := by exact_mod_cast Nat.card_pos
  have hk : Nat.card {e : Ranking P // p e} + Nat.card {e : Ranking P // p e} =
      Nat.card (Ranking P) := hcard
  have hn : ((Nat.card {e : Ranking P // p e} : ℕ) : ℚ) * 2 =
      Nat.card (Ranking P) := by simpa only [← Nat.cast_add, mul_two] using
        (congrArg (fun n : ℕ => (n : ℚ)) hk)
  unfold beforeProbability
  change (Nat.card {e : Ranking P // p e} : ℚ) / Nat.card (Ranking P) = 1/2
  apply (div_eq_iff (ne_of_gt hpos)).2
  linarith

end Twins

/-- The structural middle labels depend on the poset, not coordinates. -/
noncomputable def structuralMiddles (P : Type*) [PartialOrder P] [Fintype P] : Finset P :=
  open Classical in Finset.univ.filter (fun x => (∃ u, u < x) ∧ (∃ v, x < v))

/-- From an arbitrary finite height-three interval realization, the
magnitude threshold guarantees a balanced pair, including when twins exist. -/
theorem balance_height_three_raw
    (h3 : ∃ u x v : P, u < x ∧ x < v)
    (h4 : ¬∃ u x y v : P, u < x ∧ x < y ∧ y < v)
    (hsize : 2*((2*(structuralMiddles P).card+1)/3)+4 ≤ magnitude R) :
    ∃ x y : P, x ≠ y ∧ ¬x < y ∧ ¬y < x ∧
      (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2 := by
  classical
  by_cases hf : TwinFree (P:=P)
  · let D := canonical R hf
    have hmid : middles D = structuralMiddles P := by
      ext x
      simp only [mem_middles, middle_iff, structuralMiddles, Finset.mem_filter,
        Finset.mem_univ, true_and]
    exact improved_balance_height_three D h3 h4 (by rwa [hmid])
  · unfold TwinFree at hf
    push Not at hf
    obtain ⟨x,y,hl,hr,hne⟩ := hf
    obtain ⟨h₁,h₂⟩ := twins_incomparable hl
    exact ⟨x,y,hne,h₁,h₂,by rw [twin_probability hne hl hr]; norm_num⟩

#print axioms canonical
#print axioms twinSwap
#print axioms twin_probability
#print axioms balance_height_three_raw
#print axioms left_lt_iff
#print axioms lt_iff
#print axioms left_surj
#print axioms right_surj
#print axioms magnitude_eq_distinct_predecessors
end IntervalCanonicalization
