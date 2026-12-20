import MathProofs.HasseTreedepth.Gadget

/-!
# Cutting the linear extensions at the anchors

Every linear extension of the gadget poset lists `a₀`, then the elements of gap `0`, then `a₁`,
then the elements of gap `1`, and so on. Gap `ℓ` holds the non-petal elements strictly between
`a_ℓ` and `a_{ℓ+1}` (`Forced ℓ`) together with a set of petals that were not listed before.

`Rem ℓ Pl` is what is still to be listed right after `a_ℓ` when the petals `Pl` have already been
listed. `extCount_rem` splits its extensions at `a_{ℓ+1}`: the admissible petal sets for gap `ℓ`
are the down-closed subsets of the available petals (`Opts`).
-/

universe u v

namespace HasseTreedepth

open Elem Finset

section Facts

variable {V : Type u} {E : Type v} {r p s : ℕ} {left right : E → V}

theorem down_odd {x : Elem V E r p s} (hx : x.isAnchor = false) : down x % 2 = 1 := by
  cases x with
  | anchor i => simp [Elem.isAnchor] at hx
  | pair e i j =>
    simp only [down]
    split_ifs <;> omega
  | _ =>
    simp only [down]
    omega

theorem eq_anchor_of_down {x : Elem V E r p s} {k : ℕ} (hk : k < r + 4) (h : down x = 2 * k) :
    x = anchor ⟨k, hk⟩ := by
  cases hx : x.isAnchor
  · have := down_odd hx
    omega
  · obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor hx
    rw [down_anchor] at h
    exact congrArg anchor (Fin.ext (by simp only; omega))

theorem up_of_petal {x : Elem V E r p s} (hx : x.petal = true) : up x = 2 * r + 6 := by
  cases x <;> simp_all [Elem.petal, up]

theorem isAnchor_of_petal {x : Elem V E r p s} (hx : x.petal = true) : x.isAnchor = false := by
  cases x <;> simp_all [Elem.petal, Elem.isAnchor]

theorem petal_of_isAnchor {x : Elem V E r p s} (hx : x.isAnchor = true) : x.petal = false := by
  cases x <;> simp_all [Elem.petal, Elem.isAnchor]

theorem up_of_forced {x : Elem V E r p s} (hp : x.petal = false) (ha : x.isAnchor = false) :
    up x = down x + 1 := by
  cases x <;> simp_all [Elem.petal, Elem.isAnchor, up, down]

theorem down_petal_odd {x : Elem V E r p s} (hx : x.petal = true) : down x % 2 = 1 :=
  down_odd (isAnchor_of_petal hx)

theorem prec_anchor_right {x : Elem V E r p s} {k : Fin (r + 4)} :
    prec left right x (anchor k) ↔ up x ≤ 2 * k := by
  rw [prec_iff, Rel, down_anchor]
  exact or_iff_left (not_loc_anchor_right x k)

theorem prec_anchor_left {y : Elem V E r p s} {k : Fin (r + 4)} :
    prec left right (anchor k) y ↔ 2 * k + 1 ≤ down y := by
  rw [prec_iff, Rel, up_anchor]
  exact or_iff_left (not_loc_anchor_left k y)

/-- Inside one gap the order is the local relation. -/
theorem prec_iff_loc {x y : Elem V E r p s} (h : down y < up x) :
    prec left right x y ↔ Loc left right x y := by
  rw [prec_iff, Rel]
  exact or_iff_right (by omega)

theorem isAnchor_of_loc_left {x y : Elem V E r p s} (h : Loc left right x y) :
    x.isAnchor = false := by
  cases hx : x.isAnchor
  · rfl
  · obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor hx
    exact absurd h (not_loc_anchor_left i y)

theorem isAnchor_of_loc_right {x y : Elem V E r p s} (h : Loc left right x y) :
    y.isAnchor = false := by
  cases hy : y.isAnchor
  · rfl
  · obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor hy
    exact absurd h (not_loc_anchor_right x i)

end Facts

section Sets

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r p s : ℕ}

/-- What remains to be listed right after `a_ℓ`, when the petals `Pl` are already listed. -/
def Rem (ℓ : ℕ) (Pl : Finset (Elem V E r p s)) : Finset (Elem V E r p s) :=
  univ.filter (fun x => (x.petal = true ∧ x ∉ Pl) ∨ (x.petal = false ∧ 2 * ℓ < down x))

/-- The non-petal elements strictly between `a_ℓ` and `a_{ℓ+1}`. -/
def Forced (ℓ : ℕ) : Finset (Elem V E r p s) :=
  univ.filter (fun x => x.petal = false ∧ down x = 2 * ℓ + 1)

/-- The petals that may be listed in gap `ℓ`. -/
def Avail (ℓ : ℕ) (Pl : Finset (Elem V E r p s)) : Finset (Elem V E r p s) :=
  univ.filter (fun x => x.petal = true ∧ x ∉ Pl ∧ down x ≤ 2 * ℓ + 1)

/-- `P` contains every unlisted petal below one of its elements. -/
def DownClosed (left right : E → V) (Pl P : Finset (Elem V E r p s)) : Prop :=
  ∀ y ∈ P, ∀ x, x.petal = true → x ∉ Pl → prec left right x y → x ∈ P

open Classical in
/-- The admissible petal sets for gap `ℓ`. -/
noncomputable def Opts (left right : E → V) (ℓ : ℕ) (Pl : Finset (Elem V E r p s)) :
    Finset (Finset (Elem V E r p s)) :=
  (Avail ℓ Pl).powerset.filter (DownClosed left right Pl)

theorem mem_Rem {ℓ : ℕ} {Pl : Finset (Elem V E r p s)} {x : Elem V E r p s} :
    x ∈ Rem ℓ Pl ↔ (x.petal = true ∧ x ∉ Pl) ∨ (x.petal = false ∧ 2 * ℓ < down x) := by
  simp [Rem]

omit [DecidableEq V] [DecidableEq E] in
theorem mem_Forced {ℓ : ℕ} {x : Elem V E r p s} :
    x ∈ Forced ℓ ↔ x.petal = false ∧ down x = 2 * ℓ + 1 := by
  simp [Forced]

theorem mem_Avail {ℓ : ℕ} {Pl : Finset (Elem V E r p s)} {x : Elem V E r p s} :
    x ∈ Avail ℓ Pl ↔ x.petal = true ∧ x ∉ Pl ∧ down x ≤ 2 * ℓ + 1 := by
  simp [Avail]

theorem mem_Opts {left right : E → V} {ℓ : ℕ} {Pl P : Finset (Elem V E r p s)} :
    P ∈ Opts left right ℓ Pl ↔ P ⊆ Avail ℓ Pl ∧ DownClosed left right Pl P := by
  classical
  unfold Opts
  rw [Finset.mem_filter, Finset.mem_powerset]

end Sets

section Cut

variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {r p s : ℕ} {left right : E → V}

omit [DecidableEq V] [DecidableEq E] in
theorem isAnchor_of_Forced {ℓ : ℕ} {x : Elem V E r p s} (hx : x ∈ Forced ℓ) :
    x.isAnchor = false := by
  rw [mem_Forced] at hx
  cases ha : x.isAnchor
  · rfl
  · have : down x % 2 = 0 := by
      obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor ha
      rw [down_anchor]
      omega
    omega

omit [DecidableEq V] [DecidableEq E] in
theorem up_of_mem_Forced {ℓ : ℕ} {x : Elem V E r p s} (hx : x ∈ Forced ℓ) :
    up x = 2 * ℓ + 2 := by
  have ha := isAnchor_of_Forced hx
  rw [mem_Forced] at hx
  rw [up_of_forced hx.1 ha, hx.2]

/-- The admissible prefixes before `a_{ℓ+1}` are the forced elements of gap `ℓ` together with an
admissible petal set. -/
theorem forced_union_mem_cuts {ℓ : ℕ} (hℓ : ℓ ≤ r + 1) {Pl P : Finset (Elem V E r p s)}
    (hP : P ∈ Opts left right ℓ Pl) :
    Forced ℓ ∪ P ∈ cuts (prec left right) (Rem ℓ Pl) (anchor ⟨ℓ + 1, by omega⟩) := by
  obtain ⟨hPA, hPD⟩ := mem_Opts.1 hP
  have hPa : ∀ x ∈ P, x.petal = true ∧ x ∉ Pl ∧ down x ≤ 2 * ℓ + 1 :=
    fun x hx => mem_Avail.1 (hPA hx)
  rw [mem_cuts]
  refine ⟨fun x hx => ?_, fun x hx y hy hyx => ?_, fun y hy hyz => ?_, fun x hx hzx => ?_⟩
  · rw [Finset.mem_erase, mem_Rem]
    rcases Finset.mem_union.1 hx with hx | hx
    · have hF := mem_Forced.1 hx
      refine ⟨fun h => ?_, Or.inr ⟨hF.1, by omega⟩⟩
      rw [h, down_anchor] at hF
      simp only at hF
      omega
    · obtain ⟨h1, h2, -⟩ := hPa x hx
      refine ⟨fun h => ?_, Or.inl ⟨h1, h2⟩⟩
      rw [h] at h1
      simp [Elem.petal] at h1
  · rw [mem_Rem] at hy
    rw [prec_iff, Rel] at hyx
    rcases Finset.mem_union.1 hx with hx | hx
    · have hF := mem_Forced.1 hx
      rcases hy with ⟨hyp, -⟩ | ⟨hyp, hyd⟩
      · rcases hyx with h | h
        · rw [up_of_petal hyp] at h
          omega
        · have := petal_of_loc h hyp
          rw [hF.1] at this
          exact absurd this (by simp)
      · rcases hyx with h | h
        · have := down_lt_up y
          omega
        · exact Finset.mem_union_left _ (mem_Forced.2 ⟨hyp, by
            have := down_le_of_loc h
            omega⟩)
    · obtain ⟨hxp, -, hxd⟩ := hPa x hx
      rcases hy with ⟨hyp, hyPl⟩ | ⟨hyp, hyd⟩
      · rcases hyx with h | h
        · rw [up_of_petal hyp] at h
          omega
        · exact Finset.mem_union_right _ (hPD x hx y hyp hyPl (prec_iff.2 (Or.inr h)))
      · rcases hyx with h | h
        · have := down_lt_up y
          omega
        · exact Finset.mem_union_left _ (mem_Forced.2 ⟨hyp, by
            have := down_le_of_loc h
            omega⟩)
  · rw [prec_anchor_right] at hyz
    simp only at hyz
    rw [mem_Rem] at hy
    rcases hy with ⟨hyp, -⟩ | ⟨hyp, hyd⟩
    · rw [up_of_petal hyp] at hyz
      omega
    · cases ha : y.isAnchor
      · rw [up_of_forced hyp ha] at hyz
        exact Finset.mem_union_left _ (mem_Forced.2 ⟨hyp, by omega⟩)
      · obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor ha
        rw [up_anchor] at hyz
        rw [down_anchor] at hyd
        omega
  · rw [prec_anchor_left] at hzx
    simp only at hzx
    rcases Finset.mem_union.1 hx with hx | hx
    · rw [(mem_Forced.1 hx).2] at hzx
      omega
    · have := (hPa x hx).2.2
      omega

theorem petals_mem_Opts {ℓ : ℕ} {Pl D : Finset (Elem V E r p s)} (hℓ : ℓ ≤ r + 1)
    (hD : D ∈ cuts (prec left right) (Rem ℓ Pl) (anchor ⟨ℓ + 1, by omega⟩)) :
    D.filter (fun x => x.petal = true) ∈ Opts left right ℓ Pl := by
  obtain ⟨hsub, hdown, -, habove⟩ := mem_cuts.1 hD
  rw [mem_Opts]
  refine ⟨fun x hx => ?_, fun y hy x hxp hxPl hxy => ?_⟩
  · obtain ⟨hxD, hxp⟩ := Finset.mem_filter.1 hx
    have hxR := (Finset.mem_erase.1 (hsub hxD)).2
    rw [mem_Rem] at hxR
    have hna := habove x hxD
    rw [prec_anchor_left] at hna
    simp only at hna
    have := down_petal_odd hxp
    rcases hxR with ⟨-, hxPl⟩ | ⟨hxp', -⟩
    · exact mem_Avail.2 ⟨hxp, hxPl, by omega⟩
    · rw [hxp] at hxp'
      exact absurd hxp' (by simp)
  · obtain ⟨hyD, -⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨hdown y hyD x (mem_Rem.2 (Or.inl ⟨hxp, hxPl⟩)) hxy, hxp⟩

theorem cut_eq_forced_union {ℓ : ℕ} {Pl D : Finset (Elem V E r p s)} (hℓ : ℓ ≤ r + 1)
    (hD : D ∈ cuts (prec left right) (Rem ℓ Pl) (anchor ⟨ℓ + 1, by omega⟩)) :
    Forced ℓ ∪ D.filter (fun x => x.petal = true) = D := by
  obtain ⟨hsub, -, hbelow, habove⟩ := mem_cuts.1 hD
  ext x
  rw [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (hx | ⟨hx, -⟩)
    · have hF := mem_Forced.1 hx
      refine hbelow x (mem_Rem.2 (Or.inr ⟨hF.1, by omega⟩)) ?_
      rw [prec_anchor_right, up_of_mem_Forced hx]
      simp only
      omega
    · exact hx
  · intro hx
    cases hxp : x.petal
    · left
      have hxR := Finset.mem_erase.1 (hsub hx)
      rw [mem_Rem] at hxR
      rcases hxR.2 with ⟨h, -⟩ | ⟨-, hd⟩
      · rw [hxp] at h
        exact absurd h (by simp)
      · have hna := habove x hx
        rw [prec_anchor_left] at hna
        simp only at hna
        refine mem_Forced.2 ⟨hxp, ?_⟩
        by_contra hne
        have hx2 : down x = 2 * (ℓ + 1) := by omega
        exact hxR.1 (eq_anchor_of_down (by omega) hx2)
    · exact Or.inr ⟨hx, rfl⟩

theorem filter_petal_forced_union {ℓ : ℕ} {P : Finset (Elem V E r p s)}
    (hP : ∀ x ∈ P, x.petal = true) :
    (Forced ℓ ∪ P).filter (fun x => x.petal = true) = P := by
  ext x
  rw [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hx | hx, hxp⟩
    · rw [(mem_Forced.1 hx).1] at hxp
      exact absurd hxp (by simp)
    · exact hx
  · intro hx
    exact ⟨Or.inr hx, hP x hx⟩

theorem rem_after_cut {ℓ : ℕ} (hℓ : ℓ ≤ r + 1) {Pl P : Finset (Elem V E r p s)}
    (hP : ∀ x ∈ P, x.petal = true) :
    ((Rem ℓ Pl \ (Forced ℓ ∪ P)).erase (anchor ⟨ℓ + 1, by omega⟩)) = Rem (ℓ + 1) (Pl ∪ P) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, mem_Rem, mem_Forced]
  constructor
  · rintro ⟨hne, hR, hnFP⟩
    rw [not_or] at hnFP
    obtain ⟨hnF, hnP⟩ := hnFP
    rcases hR with ⟨hp, hPl⟩ | ⟨hp, hd⟩
    · exact Or.inl ⟨hp, by rw [not_or]; exact ⟨hPl, hnP⟩⟩
    · refine Or.inr ⟨hp, ?_⟩
      by_contra hle
      have : down x = 2 * ℓ + 1 ∨ down x = 2 * (ℓ + 1) := by omega
      rcases this with h | h
      · exact hnF ⟨hp, h⟩
      · exact hne (eq_anchor_of_down (by omega) h)
  · rintro (⟨hp, hPlP⟩ | ⟨hp, hd⟩)
    · rw [not_or] at hPlP
      refine ⟨fun he => ?_, Or.inl ⟨hp, hPlP.1⟩, ?_⟩
      · rw [he] at hp
        simp [Elem.petal] at hp
      · rw [not_or]
        refine ⟨fun hF => ?_, hPlP.2⟩
        rw [hp] at hF
        exact absurd hF.1 (by simp)
    · refine ⟨fun he => ?_, Or.inr ⟨hp, by omega⟩, ?_⟩
      · rw [he, down_anchor] at hd
        simp only at hd
        omega
      · rw [not_or]
        refine ⟨fun hF => ?_, fun hP' => ?_⟩
        · have := hF.2
          omega
        · have := hP x hP'
          rw [hp] at this
          exact absurd this (by simp)

/-- Splitting the extensions of `Rem ℓ Pl` at the anchor `a_{ℓ+1}`. -/
theorem extCount_rem (ℓ : ℕ) (hℓ : ℓ ≤ r + 1) (Pl : Finset (Elem V E r p s)) :
    extCount (prec left right) (Rem ℓ Pl) =
      ∑ P ∈ Opts left right ℓ Pl, extCount (prec left right) (Forced ℓ ∪ P) *
        extCount (prec left right) (Rem (ℓ + 1) (Pl ∪ P)) := by
  have hz : (anchor ⟨ℓ + 1, by omega⟩ : Elem V E r p s) ∈ Rem ℓ Pl := by
    rw [mem_Rem]
    exact Or.inr ⟨rfl, by rw [down_anchor]; simp only; omega⟩
  rw [extCount_cut hz]
  refine Finset.sum_nbij' (fun D => D.filter (fun x => x.petal = true)) (fun P => Forced ℓ ∪ P)
    (fun D hD => petals_mem_Opts hℓ hD) (fun P hP => forced_union_mem_cuts hℓ hP)
    (fun D hD => cut_eq_forced_union hℓ hD) (fun P hP => ?_) (fun D hD => ?_)
  · exact filter_petal_forced_union fun x hx =>
      (mem_Avail.1 ((mem_Opts.1 hP).1 hx)).1
  · conv_lhs => rw [← cut_eq_forced_union hℓ hD]
    rw [rem_after_cut hℓ (fun x hx => (Finset.mem_filter.1 hx).2)]

theorem mem_Rem_zero {x : Elem V E r p s} (hx : x ≠ anchor 0) :
    x ∈ Rem 0 (∅ : Finset (Elem V E r p s)) := by
  rw [mem_Rem]
  cases hxp : x.petal
  · right
    refine ⟨rfl, ?_⟩
    cases ha : x.isAnchor
    · have := down_odd ha
      omega
    · obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor ha
      rw [down_anchor]
      have : (i : ℕ) ≠ 0 := fun h => hx (congrArg anchor (Fin.ext (by simp [h])))
      omega
  · exact Or.inl ⟨rfl, Finset.notMem_empty x⟩

/-- The anchor `a₀` comes first. -/
theorem extCount_univ :
    extCount (prec left right) (univ : Finset (Elem V E r p s)) =
      extCount (prec left right) (Rem 0 (∅ : Finset (Elem V E r p s))) := by
  have hu : (univ : Finset (Elem V E r p s)) = {anchor 0} ∪ Rem 0 ∅ := by
    ext x
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_singleton]
    by_cases hx : x = anchor 0
    · exact Or.inl hx
    · exact Or.inr (mem_Rem_zero hx)
  rw [hu, extCount_union_of_below, extCount_singleton, one_mul]
  · rw [Finset.disjoint_singleton_left, mem_Rem]
    simp [Elem.petal, down_anchor]
  · intro a ha b hb
    rw [Finset.mem_singleton] at ha
    subst ha
    rw [prec_anchor_left]
    rw [mem_Rem] at hb
    simp only [Fin.val_zero]
    rcases hb with ⟨hbp, -⟩ | ⟨-, hb⟩
    · have := down_petal_odd hbp
      omega
    · omega

/-- After `a_{r+2}` only petals and the top anchor remain. -/
theorem extCount_rem_last (Pl : Finset (Elem V E r p s)) :
    extCount (prec left right) (Rem (r + 2) Pl) =
      extCount (prec left right) (univ.filter (fun x => x.petal = true ∧ x ∉ Pl)) := by
  have hu : Rem (r + 2) Pl =
      univ.filter (fun x => x.petal = true ∧ x ∉ Pl) ∪ {anchor ⟨r + 3, by omega⟩} := by
    ext x
    rw [mem_Rem, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨hxp, hd⟩)
      · exact Or.inl h
      · right
        cases ha : x.isAnchor
        · have := down_odd ha
          cases x <;> simp_all [down, Elem.isAnchor, Elem.petal] <;> omega
        · obtain ⟨i, rfl⟩ := eq_anchor_of_isAnchor ha
          rw [down_anchor] at hd
          exact congrArg anchor (Fin.ext (by simp only; omega))
    · rintro (h | rfl)
      · exact Or.inl h
      · exact Or.inr ⟨rfl, by rw [down_anchor]; simp only; omega⟩
  rw [hu, extCount_union_of_below, extCount_singleton, mul_one]
  · rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    simp [Elem.petal]
  · intro a ha b hb
    rw [Finset.mem_singleton] at hb
    subst hb
    rw [prec_anchor_right, up_of_petal (Finset.mem_filter.1 ha).2.1]
    show 2 * r + 6 ≤ 2 * (r + 3)
    omega

end Cut

end HasseTreedepth
