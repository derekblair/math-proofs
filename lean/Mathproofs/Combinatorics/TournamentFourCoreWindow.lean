import Mathlib

/-! Arithmetic and finite fresh-seat allocation behind the four-core window
certificate. This module does not assume a bounded total bundle size. -/

namespace Sumner.FourCore

variable {V : Type*} [DecidableEq V]

/-- A single signed leaf bundle at a window anchor. The pool is its actual
    exterior compatible set, not a symbolic estimate. -/
structure WindowJob (V : Type*) where
  leaves : ℕ
  inside : ℕ
  credit : ℕ
  pool : Finset V

def WindowJob.demand (j : WindowJob V) : ℕ := j.leaves - j.inside

def WindowJob.cap (j : WindowJob V) : WindowJob V :=
  {j with leaves := min j.leaves 3}

def mass (js : List (WindowJob V)) : ℕ := (js.map WindowJob.demand).sum
def insideMass (js : List (WindowJob V)) : ℕ := (js.map WindowJob.inside).sum
def total (js : List (WindowJob V)) : ℕ := (js.map WindowJob.leaves).sum

def WindowJob.valid (j : WindowJob V) : Prop :=
  j.inside ≤ j.leaves ∧ j.inside ≤ 2

/-- The normalized sufficient inequalities of the proof packet, for one
    exterior side with a fixed core injection and fixed inside placements. -/
def Fits (e : ℤ) (js : List (WindowJob V)) : Prop :=
  -(2 * (total js : ℤ)) ≤ e ∧
  ∀ (pre : List (WindowJob V)) (j : WindowJob V) (tail : List (WindowJob V)),
    js = pre ++ j :: tail → 0 < j.demand →
      (j.credit : ℤ) - 1 - 2 * (insideMass js : ℤ) - 2 * (mass tail : ℤ) ≤ e

private theorem cap_active {j : WindowJob V} (h : j.inside ≤ 2)
    (hp : 0 < j.demand) : 0 < j.cap.demand := by
  have hh : j.inside < j.leaves := by
    unfold WindowJob.demand at hp
    omega
  change 0 < min j.leaves 3 - j.inside
  have hm : j.inside < min j.leaves 3 := lt_min hh (by omega)
  omega

private theorem cap_mass_le (js : List (WindowJob V)) :
    mass (js.map WindowJob.cap) ≤ mass js := by
  induction js with
  | nil => simp [mass]
  | cons j js ih =>
    have hj : j.cap.demand ≤ j.demand := by
      change min j.leaves 3 - j.inside ≤ j.leaves - j.inside
      exact Nat.sub_le_sub_right (min_le_left _ _) _
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem cap_total_le (js : List (WindowJob V)) :
    total (js.map WindowJob.cap) ≤ total js := by
  induction js with
  | nil => simp [total]
  | cons j js ih =>
    have hj : j.cap.leaves ≤ j.leaves := min_le_left _ _
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem cap_inside_eq (js : List (WindowJob V)) :
    insideMass (js.map WindowJob.cap) = insideMass js := by
  induction js with
  | nil => simp [insideMass]
  | cons j js ih =>
    simp only [insideMass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih] <;> rfl

/-- A certificate for counts capped at three proves the same inequalities
    for arbitrary actual counts. In particular no new positive exterior
    job appears: any positive job that was reduced still has enough demand
    to survive subtracting the at most two inside seats. -/
theorem fits_of_capped (e : ℤ) (js : List (WindowJob V))
    (valid : ∀ j ∈ js, j.valid) (h : Fits e (js.map WindowJob.cap)) :
    Fits e js := by
  constructor
  · have hc := cap_total_le js
    have hw := h.1
    omega
  · intro pre j tail hdecomp hj
    have hmem : j ∈ js := by rw [hdecomp]; simp
    have ha := cap_active (valid j hmem).2 hj
    have hdecomp' : js.map WindowJob.cap =
        pre.map WindowJob.cap ++ j.cap :: tail.map WindowJob.cap := by
      rw [hdecomp, List.map_append, List.map_cons]
    have hb := h.2 _ _ _ hdecomp' ha
    have hm := cap_mass_le tail
    rw [cap_inside_eq] at hb
    change (j.credit : ℤ) - 1 - 2 * (insideMass js : ℤ) -
      2 * (mass (tail.map WindowJob.cap) : ℤ) ≤ e at hb
    omega

/-- Actual allocated seat sets, with the used union recorded inductively.
    Each constructor is a real disjoint allocation, not a count-only
    saturation assertion. -/
inductive Allocation : List (WindowJob V) → Finset V → Prop where
  | nil : Allocation [] ∅
  | cons {j : WindowJob V} {js : List (WindowJob V)} {P U : Finset V} :
      P ⊆ j.pool → P.card = j.demand → Disjoint P U → Allocation js U →
      Allocation (j :: js) (P ∪ U)

private theorem alloc_of_prefix (js : List (WindowJob V)) (F : Finset V)
    (h : ∀ (pre : List (WindowJob V)) (j : WindowJob V) (tail : List (WindowJob V)),
      js = pre ++ j :: tail → 0 < j.demand →
      F.card + mass pre + j.demand ≤ j.pool.card) :
    ∃ U, Disjoint F U ∧ Allocation js U := by
  induction js generalizing F with
  | nil => exact ⟨∅, by simp, Allocation.nil⟩
  | cons j js ih =>
    have hc : j.demand ≤ (j.pool \ F).card := by
      by_cases hj : 0 < j.demand
      · have hb := h [] j js rfl hj
        have hu : j.pool.card ≤ (j.pool \ F).card + F.card :=
          Finset.card_le_card_sdiff_add_card
        change F.card + 0 + j.demand ≤ j.pool.card at hb
        omega
      · omega
    obtain ⟨P,hP,hcP⟩ := Finset.exists_subset_card_eq hc
    have hpool : P ⊆ j.pool := by
      intro z hz
      exact (Finset.mem_sdiff.mp (hP hz)).1
    have hFP : Disjoint F P := by
      refine Finset.disjoint_left.mpr ?_
      intro z hF hz
      exact (Finset.mem_sdiff.mp (hP hz)).2 hF
    have hcard : (F ∪ P).card = F.card + j.demand := by
      rw [Finset.card_union_of_disjoint hFP, hcP]
    have ht (pre : List (WindowJob V)) (k : WindowJob V) (tail : List (WindowJob V))
        (he : js = pre ++ k :: tail) (hk : 0 < k.demand) :
        (F ∪ P).card + mass pre + k.demand ≤ k.pool.card := by
      have hb := h (j :: pre) k tail (by simp only [List.cons_append, he]) hk
      change F.card + (j.demand + mass pre) + k.demand ≤ k.pool.card at hb
      rw [hcard]
      omega
    obtain ⟨U,hFU,hAlloc⟩ := ih (F ∪ P) ht
    have hDU := Finset.disjoint_left.mp hFU
    have hPU : Disjoint P U := by
      refine Finset.disjoint_left.mpr ?_
      intro z hp hu
      exact hDU (Finset.mem_union.mpr (Or.inr hp)) hu
    refine ⟨P ∪ U, Finset.disjoint_left.mpr ?_, Allocation.cons hpool hcP hPU hAlloc⟩
    intro z hz hzu
    rcases Finset.mem_union.mp hzu with hp | hu
    · exact Finset.disjoint_left.mp hFP hz hp
    · exact hDU (Finset.mem_union.mpr (Or.inl hz)) hu

private theorem mass_plus_inside (js : List (WindowJob V))
    (valid : ∀ j ∈ js, j.valid) : mass js + insideMass js = total js := by
  induction js with
  | nil => simp [mass,insideMass,total]
  | cons j js ih =>
    have hj := (valid j (by simp)).1
    have hk := ih (fun k hk => valid k (by simp [hk]))
    have hjob : j.demand + j.inside = j.leaves := Nat.sub_add_cancel hj
    change (j.demand + mass js) + (j.inside + insideMass js) = j.leaves + total js
    calc
      _ = (j.demand + j.inside) + (mass js + insideMass js) := by ac_rfl
      _ = j.leaves + total js := by rw [hjob, hk]

theorem mass_append (xs ys : List (WindowJob V)) :
    mass (xs ++ ys) = mass xs + mass ys := by
  simp [mass, List.sum_append]

/-- Exact exterior credit from one longer-interval feedback inequality.
    The compatible central seats are counted once and removed once.
    Works equally for the first and last endpoint of the interval. -/
theorem exterior_feedback_of_interval (W : ℤ) (m k K credit : ℕ)
    (balance : (credit : ℤ) = 2 * (k : ℤ) - (m : ℤ))
    (endpoint : W + (m : ℤ) ≤ 2 * ((K : ℤ) + (k : ℤ))) :
    W - (credit : ℤ) ≤ 2 * (K : ℤ) := by
  omega

/-- From one saturated row and actual exterior feedback bounds to an
    injective disjoint allocation for every unsaturated size vector.
    The only geometric premise here is the exact exterior-pool estimate,
    in doubled integer form; this file does not formalize median orders. -/
theorem alloc_of_capped_window (e W : ℤ) (js : List (WindowJob V))
    (valid : ∀ j ∈ js, j.valid)
    (certificate : Fits e (js.map WindowJob.cap))
    (width : W = 2 * (total js : ℤ) + e)
    (feedback : ∀ j ∈ js, W - (j.credit : ℤ) ≤ 2 * (j.pool.card : ℤ)) :
    ∃ U, Allocation js U := by
  have hd := fits_of_capped e js valid certificate
  have hbal := mass_plus_inside js valid
  have pref (pre : List (WindowJob V)) (j : WindowJob V) (tail : List (WindowJob V))
      (he : js = pre ++ j :: tail) (hj : 0 < j.demand) :
      (∅ : Finset V).card + mass pre + j.demand ≤ j.pool.card := by
    have hf := feedback j (by rw [he]; simp)
    have hn := hd.2 pre j tail he hj
    have hm : mass js = mass pre + (j.demand + mass tail) := by
      rw [he, mass_append]
      rfl
    simp only [Finset.card_empty, zero_add]
    omega
  obtain ⟨U,_,hU⟩ := alloc_of_prefix js ∅ pref
  exact ⟨U,hU⟩

/-- Every allocated seat remains inside the chosen exterior region, and
    the resulting union has exactly the sum of the actual demands. -/
theorem allocation_geometry {js : List (WindowJob V)} {U W : Finset V}
    (h : Allocation js U) (inside : ∀ j ∈ js, j.pool ⊆ W) :
    U ⊆ W ∧ U.card = mass js := by
  induction h with
  | nil => simp [mass]
  | @cons j js P Q hP hPc hD hRest ih =>
    have hJ := inside j (by simp)
    have hT : ∀ k ∈ js, k.pool ⊆ W := fun k hk => inside k (by simp [hk])
    obtain ⟨hQS,hQc⟩ := ih hT
    constructor
    · intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact hJ (hP h)
      · exact hQS h
    · rw [Finset.card_union_of_disjoint hD, hPc, hQc]
      rfl

/-- The two exterior allocations are genuinely disjoint when the actual
    regions are disjoint; each independently works at unbounded sizes. -/
theorem alloc_opposite_sides_of_capped
    (eL WL eR WR : ℤ) (ls rs : List (WindowJob V)) (left right : Finset V)
    (regions : Disjoint left right)
    (vl : ∀ j ∈ ls, j.valid) (vr : ∀ j ∈ rs, j.valid)
    (cl : Fits eL (ls.map WindowJob.cap)) (cr : Fits eR (rs.map WindowJob.cap))
    (wl : WL = 2 * (total ls : ℤ) + eL) (wr : WR = 2 * (total rs : ℤ) + eR)
    (fl : ∀ j ∈ ls, WL - (j.credit : ℤ) ≤ 2 * (j.pool.card : ℤ))
    (fr : ∀ j ∈ rs, WR - (j.credit : ℤ) ≤ 2 * (j.pool.card : ℤ))
    (il : ∀ j ∈ ls, j.pool ⊆ left) (ir : ∀ j ∈ rs, j.pool ⊆ right) :
    ∃ L R : Finset V, Allocation ls L ∧ Allocation rs R ∧
      L ⊆ left ∧ R ⊆ right ∧ Disjoint L R ∧ L.card = mass ls ∧ R.card = mass rs := by
  obtain ⟨L,hL⟩ := alloc_of_capped_window eL WL ls vl cl wl fl
  obtain ⟨R,hR⟩ := alloc_of_capped_window eR WR rs vr cr wr fr
  obtain ⟨hl,hLcard⟩ := allocation_geometry hL il
  obtain ⟨hr,hRcard⟩ := allocation_geometry hR ir
  refine ⟨L,R,hL,hR,hl,hr,Finset.disjoint_left.mpr ?_,hLcard,hRcard⟩
  intro z hzL hzR
  exact Finset.disjoint_left.mp regions (hl hzL) (hr hzR)

#print axioms Sumner.FourCore.exterior_feedback_of_interval
#print axioms Sumner.FourCore.fits_of_capped
#print axioms Sumner.FourCore.alloc_of_capped_window
#print axioms Sumner.FourCore.allocation_geometry
#print axioms Sumner.FourCore.alloc_opposite_sides_of_capped

end Sumner.FourCore
