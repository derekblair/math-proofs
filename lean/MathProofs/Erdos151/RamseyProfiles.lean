import MathProofs.Erdos151.RamseyClassRows

/-! Profiles of the labels of two or three marks, and their enumeration.

A profile gives the number of residual vertices carrying each label of
two or three marks, by the bit mask of the label. The labels are listed
by size and then lexicographically. `Prof.enum` lists the profiles with
a given number of labels and incidences whose degrees lie in windows:
the multiplicity of one label is chosen after those of the earlier
labels, and the search stops at a state that cannot be completed,
because a mark needs more labels than remain, the needs exceed the
remaining incidences, the remaining incidences do not fit in the
remaining slack, or they do not match the remaining labels. The
enumeration is complete (`Prof.mem_enum`). The sorted vectors of
private-group sizes are enumerated in the same way (`Vec.mem_sorted`).
Masks keep the kernel computations free of sets of marks. -/
open Finset

namespace Erdos151

/-- Six numbers, one per mark. -/
abbrev Prof.Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The number at one mark. -/
def Prof.get6 : Prof.Six → Fin 6 → ℕ
  | d, ⟨0, _⟩ => d.1
  | d, ⟨1, _⟩ => d.2.1
  | d, ⟨2, _⟩ => d.2.2.1
  | d, ⟨3, _⟩ => d.2.2.2.1
  | d, ⟨4, _⟩ => d.2.2.2.2.1
  | d, ⟨5, _⟩ => d.2.2.2.2.2

/-- A mark is in a mask. -/
def Prof.hasBit : ℕ → Fin 6 → Bool
  | b, ⟨0, _⟩ => decide (b % 2 = 1)
  | b, ⟨1, _⟩ => decide (b / 2 % 2 = 1)
  | b, ⟨2, _⟩ => decide (b / 4 % 2 = 1)
  | b, ⟨3, _⟩ => decide (b / 8 % 2 = 1)
  | b, ⟨4, _⟩ => decide (b / 16 % 2 = 1)
  | b, ⟨5, _⟩ => decide (b / 32 % 2 = 1)

/-- Six numbers from a function on the marks. -/
def Prof.ofFun (f : Fin 6 → ℕ) : Prof.Six := (f 0, f 1, f 2, f 3, f 4, f 5)

theorem Prof.get6_ofFun (f : Fin 6 → ℕ) (a : Fin 6) : Prof.get6 (Prof.ofFun f) a = f a := by
  fin_cases a <;> rfl

theorem Prof.Six.ext {d d' : Prof.Six} (h : ∀ a : Fin 6, Prof.get6 d a = Prof.get6 d' a) : d = d' := by
  obtain ⟨a, b, c, e, f, g⟩ := d
  obtain ⟨a', b', c', e', f', g'⟩ := d'
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [Prof.get6] at h0 h1 h2 h3 h4 h5
  simp only [h0, h1, h2, h3, h4, h5]

/-- Six zeros. -/
def Prof.zero : Prof.Six := (0, 0, 0, 0, 0, 0)

theorem Prof.get6_zero (a : Fin 6) : Prof.get6 Prof.zero a = 0 := by fin_cases a <;> rfl

/-- The sum of the six numbers. -/
def Prof.sum6 (d : Prof.Six) : ℕ := d.1 + d.2.1 + d.2.2.1 + d.2.2.2.1 + d.2.2.2.2.1 + d.2.2.2.2.2

theorem Prof.sum6_eq (d : Prof.Six) : ∑ a : Fin 6, Prof.get6 d a = Prof.sum6 d := by
  rw [Fin.sum_univ_six]
  rfl

/-- Lower the numbers at the marks of a mask. -/
def Prof.lower (d : Prof.Six) (b : ℕ) (m : ℕ) : Prof.Six :=
  (if Prof.hasBit b 0 then d.1 - m else d.1, if Prof.hasBit b 1 then d.2.1 - m else d.2.1,
    if Prof.hasBit b 2 then d.2.2.1 - m else d.2.2.1,
    if Prof.hasBit b 3 then d.2.2.2.1 - m else d.2.2.2.1,
    if Prof.hasBit b 4 then d.2.2.2.2.1 - m else d.2.2.2.2.1,
    if Prof.hasBit b 5 then d.2.2.2.2.2 - m else d.2.2.2.2.2)

theorem Prof.get6_lower (d : Prof.Six) (b : ℕ) (m : ℕ) (a : Fin 6) :
    Prof.get6 (Prof.lower d b m) a = if Prof.hasBit b a then Prof.get6 d a - m else Prof.get6 d a := by
  fin_cases a <;> simp [Prof.lower, Prof.get6]

/-- The smallest number at the marks of a mask, below a bound at the other marks. -/
def Prof.min6 (d : Prof.Six) (b : ℕ) (k : ℕ) : ℕ :=
  Nat.min (if Prof.hasBit b 0 then Prof.get6 d 0 else k)
    (Nat.min (if Prof.hasBit b 1 then Prof.get6 d 1 else k)
      (Nat.min (if Prof.hasBit b 2 then Prof.get6 d 2 else k)
        (Nat.min (if Prof.hasBit b 3 then Prof.get6 d 3 else k)
          (Nat.min (if Prof.hasBit b 4 then Prof.get6 d 4 else k)
            (if Prof.hasBit b 5 then Prof.get6 d 5 else k)))))

theorem Prof.le_min6 {d : Prof.Six} {b : ℕ} {k m : ℕ} :
    m ≤ Prof.min6 d b k ↔ ∀ a : Fin 6, m ≤ (if Prof.hasBit b a then Prof.get6 d a else k) := by
  simp only [Prof.min6, Nat.le_min]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ a
    fin_cases a <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

/-- A state can be its own end: nothing is needed and no incidences remain. -/
def Prof.done (need : Prof.Six) (e : ℕ) : Bool := decide (need = Prof.zero ∧ e = 0)

theorem Prof.done_eq_true {need : Prof.Six} {e : ℕ} :
    Prof.done need e = true ↔ (∀ a : Fin 6, Prof.get6 need a = 0) ∧ e = 0 := by
  unfold Prof.done
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun a => Prof.get6_zero a, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨Prof.Six.ext fun a => by rw [h a, Prof.get6_zero], rfl⟩

/-- The conditions under which a state can still be completed, one
conjunction per mark: no mark needs more labels than remain, the needs fit
in the remaining incidences, the remaining incidences fit in the remaining
slack, and they match the number of remaining labels. -/
def Prof.feasible (k e : ℕ) (need slack : Prof.Six) (card : ℕ) : Bool :=
  decide (Prof.get6 need 0 ≤ k ∧ Prof.get6 need 1 ≤ k ∧ Prof.get6 need 2 ≤ k ∧ Prof.get6 need 3 ≤ k ∧
    Prof.get6 need 4 ≤ k ∧ Prof.get6 need 5 ≤ k ∧ Prof.sum6 need ≤ e ∧ e ≤ Prof.sum6 slack ∧
    card * k ≤ e ∧ e ≤ 3 * k)

theorem Prof.feasible_eq_true {k e : ℕ} {need slack : Prof.Six} {card : ℕ} :
    Prof.feasible k e need slack card = true ↔
      (∀ a : Fin 6, Prof.get6 need a ≤ k) ∧ Prof.sum6 need ≤ e ∧ e ≤ Prof.sum6 slack ∧
        card * k ≤ e ∧ e ≤ 3 * k := by
  unfold Prof.feasible
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨?_, h7, h8, h9, h10⟩
    intro a
    fin_cases a <;> assumption
  · rintro ⟨h, h7, h8, h9, h10⟩
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h7, h8, h9, h10⟩

/-- A profile gives the number of vertices carrying each label, by the mask
of the label. -/
abbrev Profile := ℕ → ℕ

/-- Set the multiplicity of one label. -/
def Prof.set (p : Profile) (b : ℕ) (m : ℕ) : Profile := fun d => if d = b then m else p d

/-- Fold over the multiplicities `0`, …, `n - 1` with a list as accumulator. -/
def Prof.foldUpTo (f : ℕ → List Profile → List Profile) : ℕ → List Profile → List Profile
  | 0, acc => acc
  | m + 1, acc => f m (Prof.foldUpTo f m acc)

/-- The profiles on the remaining labels, each put in front of `acc`:
`k` labels and `e` incidences remain, `need` is how many more labels each
mark needs and `slack` how many more it may receive, and `p` gives the
multiplicities so far. The multiplicities of a label are folded over with
the accumulator, so that the kernel never rebuilds a list. -/
def Prof.enumAux : List (ℕ × ℕ) → ℕ → ℕ → Prof.Six → Prof.Six → Profile → List Profile → List Profile
  | _, 0, e, need, _, p, acc => if Prof.done need e then p :: acc else acc
  | [], _, _, _, _, _, acc => acc
  | c :: cs, k + 1, e, need, slack, p, acc =>
      if Prof.feasible (k + 1) e need slack c.2 then
        Prof.foldUpTo (fun m acc' =>
          Prof.enumAux cs (k + 1 - m) (e - m * c.2) (Prof.lower need c.1 m) (Prof.lower slack c.1 m)
            (Prof.set p c.1 m) acc') (Prof.min6 slack c.1 (Nat.min (k + 1) (e / c.2)) + 1) acc
      else acc

/-- The profiles on the remaining labels. -/
def Prof.enum (cs : List (ℕ × ℕ)) (k e : ℕ) (need slack : Prof.Six) (p : Profile) : List Profile :=
  Prof.enumAux cs k e need slack p []

/-- The singletons. -/
def Prof.singles : List (Finset (Fin 6)) := (List.finRange 6).map fun a : Fin 6 => ({a} : Finset (Fin 6))

/-- Extend every set of a list by one larger mark. -/
def Prof.extend (ls : List (Finset (Fin 6))) : List (Finset (Fin 6)) :=
  ls.flatMap fun c =>
    ((List.finRange 6).filter fun b : Fin 6 => c.sup id < b).map fun b : Fin 6 => insert b c

/-- The labels of two or three marks: by size, then lexicographically. -/
def Prof.labs : List (Finset (Fin 6)) :=
  Prof.extend Prof.singles ++ Prof.extend (Prof.extend Prof.singles)

/-- The labels with their masks and sizes: the pairs of marks, then the
triples, in lexicographic order. The list is data, so that the kernel
does not recompute it at every step of the enumeration. -/
def Prof.labels : List (ℕ × ℕ) :=
  [(3, 2), (5, 2), (9, 2), (17, 2), (33, 2), (6, 2), (10, 2), (18, 2), (34, 2), (12, 2), (20, 2),
    (36, 2), (24, 2), (40, 2), (48, 2), (7, 3), (11, 3), (19, 3), (35, 3), (13, 3), (21, 3), (37, 3),
    (25, 3), (41, 3), (49, 3), (14, 3), (22, 3), (38, 3), (26, 3), (42, 3), (50, 3), (28, 3), (44, 3),
    (52, 3), (56, 3)]

/-- The data lists the labels of two or three marks with their masks and sizes. -/
theorem Prof.labels_eq : Prof.labels = Prof.labs.map fun c => (Finset.mask c, c.card) := by
  decide +kernel

/-- The masks of the labels. -/
def Prof.masks : List ℕ := Prof.labels.map Prod.fst

/-- The image of the set of marks of a mask under a renaming, as a mask. -/
def Prof.imageMask (f : Fin 6 → Fin 6) (b : ℕ) : ℕ :=
  (((((if Prof.hasBit b 0 then 2 ^ ((f 0 : ℕ)) else 0) +
    (if Prof.hasBit b 1 then 2 ^ ((f 1 : ℕ)) else 0)) +
    (if Prof.hasBit b 2 then 2 ^ ((f 2 : ℕ)) else 0)) +
    (if Prof.hasBit b 3 then 2 ^ ((f 3 : ℕ)) else 0)) +
    (if Prof.hasBit b 4 then 2 ^ ((f 4 : ℕ)) else 0)) +
    (if Prof.hasBit b 5 then 2 ^ ((f 5 : ℕ)) else 0)

theorem Prof.imageMask_eq (f : Fin 6 → Fin 6) (b : ℕ) :
    Prof.imageMask f b = ∑ a : Fin 6, if Prof.hasBit b a then 2 ^ ((f a : ℕ)) else 0 := by
  rw [Fin.sum_univ_six]
  rfl

/-- The marks of the mask of a set of marks are its marks. -/
theorem Prof.hasBit_mask : ∀ (c : Finset (Fin 6)) (a : Fin 6),
    Prof.hasBit (Finset.mask c) a = decide (a ∈ c) := by decide +kernel

/-- The mask of the image of a set of marks is the image of its mask. -/
theorem Prof.imageMask_mask (f : Fin 6 → Fin 6) (hf : Function.Bijective f) (c : Finset (Fin 6)) :
    Prof.imageMask f (Finset.mask c) = Finset.mask (c.image f) := by
  rw [Prof.imageMask_eq, Finset.mask_eq_sum (c.image f), Finset.sum_image (fun x _ y _ h => hf.injective h)]
  have h : (∑ x ∈ c, 2 ^ ((f x : ℕ))) =
      ∑ a : Fin 6, if a ∈ c then 2 ^ ((f a : ℕ)) else 0 := by
    rw [← Finset.sum_filter (fun a => a ∈ c) (fun a => 2 ^ ((f a : ℕ))), filter_mem_eq_inter,
      univ_inter]
  rw [h]
  simp only [Prof.hasBit_mask, decide_eq_true_eq]

/-- The labels of a list at a mark, by a profile. -/
def Prof.deg (cs : List (ℕ × ℕ)) (ν : Profile) (a : Fin 6) : ℕ :=
  ∑ c ∈ cs.toFinset, if Prof.hasBit c.1 a then ν c.1 else 0

/-- The number of labels of a list, by a profile. -/
def Prof.rcount (cs : List (ℕ × ℕ)) (ν : Profile) : ℕ := ∑ c ∈ cs.toFinset, ν c.1

/-- The incidences of the labels of a list, by a profile. -/
def Prof.rinc (cs : List (ℕ × ℕ)) (ν : Profile) : ℕ := ∑ c ∈ cs.toFinset, c.2 * ν c.1

theorem Prof.deg_cons {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} (hc : c ∉ cs) (ν : Profile) (a : Fin 6) :
    Prof.deg (c :: cs) ν a = (if Prof.hasBit c.1 a then ν c.1 else 0) + Prof.deg cs ν a := by
  unfold Prof.deg
  rw [List.toFinset_cons, sum_insert (by simpa using hc)]

theorem Prof.rcount_cons {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} (hc : c ∉ cs) (ν : Profile) :
    Prof.rcount (c :: cs) ν = ν c.1 + Prof.rcount cs ν := by
  unfold Prof.rcount
  rw [List.toFinset_cons, sum_insert (by simpa using hc)]

theorem Prof.rinc_cons {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} (hc : c ∉ cs) (ν : Profile) :
    Prof.rinc (c :: cs) ν = c.2 * ν c.1 + Prof.rinc cs ν := by
  unfold Prof.rinc
  rw [List.toFinset_cons, sum_insert (by simpa using hc)]

theorem Prof.deg_le_rcount (cs : List (ℕ × ℕ)) (ν : Profile) (a : Fin 6) :
    Prof.deg cs ν a ≤ Prof.rcount cs ν := by
  unfold Prof.deg Prof.rcount
  apply sum_le_sum
  intro c mc
  by_cases h : Prof.hasBit c.1 a = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact Nat.zero_le _

/-- The incidences of a list of labels are the degrees at all marks. -/
theorem Prof.sum_deg (cs : List (ℕ × ℕ)) (ν : Profile)
    (hs : ∀ c ∈ cs, ∑ a : Fin 6, (if Prof.hasBit c.1 a then 1 else 0) = c.2) :
    ∑ a : Fin 6, Prof.deg cs ν a = Prof.rinc cs ν := by
  unfold Prof.deg Prof.rinc
  rw [sum_comm]
  apply sum_congr rfl
  intro c mc
  calc ∑ a : Fin 6, (if Prof.hasBit c.1 a then ν c.1 else 0)
      = ∑ a : Fin 6, (if Prof.hasBit c.1 a then 1 else 0) * ν c.1 := by
        apply sum_congr rfl
        intro a _
        by_cases h : Prof.hasBit c.1 a = true
        · rw [ite_eq_left h, ite_eq_left h, one_mul]
        · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    _ = (∑ a : Fin 6, (if Prof.hasBit c.1 a then 1 else 0)) * ν c.1 := by rw [Finset.sum_mul]
    _ = c.2 * ν c.1 := by rw [hs c (List.mem_toFinset.mp mc)]

/-- The incidences of a list of labels of two or three marks. -/
theorem Prof.rinc_bounds (cs : List (ℕ × ℕ)) (ν : Profile)
    (hc : ∀ c ∈ cs, 2 ≤ c.2 ∧ c.2 ≤ 3) :
    2 * Prof.rcount cs ν ≤ Prof.rinc cs ν ∧ Prof.rinc cs ν ≤ 3 * Prof.rcount cs ν := by
  unfold Prof.rinc Prof.rcount
  constructor
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro c mc
    exact Nat.mul_le_mul ((hc c (List.mem_toFinset.mp mc)).1) (le_refl _)
  · calc ∑ c ∈ cs.toFinset, c.2 * ν c.1 ≤ ∑ c ∈ cs.toFinset, 3 * ν c.1 :=
      sum_le_sum fun c mc => Nat.mul_le_mul ((hc c (List.mem_toFinset.mp mc)).2) (le_refl _)
    _ = 3 * ∑ c ∈ cs.toFinset, ν c.1 := by rw [Finset.mul_sum]

/-- The labels of two or three marks are listed once. -/
theorem Prof.labs_nodup : Prof.labs.Nodup := by decide +kernel

/-- Their sizes. -/
theorem Prof.labs_card : ∀ c ∈ Prof.labs, 2 ≤ c.card ∧ c.card ≤ 3 := by decide +kernel

/-- Every label of two or three marks is listed. -/
theorem Prof.mem_labs : ∀ c : Finset (Fin 6), c.card = 2 ∨ c.card = 3 → c ∈ Prof.labs := by
  decide +kernel

/-- The labels, with their masks and sizes, are listed once and by size. -/
theorem Prof.labels_nodup : Prof.labels.Nodup := by decide +kernel

theorem Prof.labels_pairwise : Prof.labels.Pairwise (fun c d => c.2 ≤ d.2) := by decide +kernel

theorem Prof.labels_length : Prof.labels.length = 35 := by decide +kernel

theorem Prof.labels_mem {c : Finset (Fin 6)} (h : c ∈ Prof.labs) :
    (Finset.mask c, c.card) ∈ Prof.labels := by
  rw [Prof.labels_eq]
  exact List.mem_map_of_mem h

/-- The mask of a listed label is among the masks. -/
theorem Prof.mask_mem_masks {c : Finset (Fin 6)} (h : c ∈ Prof.labs) : Finset.mask c ∈ Prof.masks := by
  rw [Prof.masks]
  exact List.mem_map_of_mem h

/-- The sizes of the labels. -/
theorem Prof.labels_sizes : ∀ c ∈ Prof.labels, 2 ≤ c.2 ∧ c.2 ≤ 3 := by decide +kernel

/-- The size of a label is the number of its marks. -/
theorem Prof.labels_sum : ∀ c ∈ Prof.labels, ∑ a : Fin 6, (if Prof.hasBit c.1 a then 1 else 0) = c.2 := by
  decide +kernel

/-- The size of a label bounds the sizes of a list that lists it first. -/
theorem Prof.card_le_rinc (cs : List (ℕ × ℕ)) (ν : Profile) (c : ℕ × ℕ)
    (h : ∀ d ∈ cs, c.2 ≤ d.2) : c.2 * Prof.rcount cs ν ≤ Prof.rinc cs ν := by
  unfold Prof.rcount Prof.rinc
  rw [Finset.mul_sum]
  exact sum_le_sum fun d md => Nat.mul_le_mul_right _ (h d (List.mem_toFinset.mp md))

/-- The accumulator only receives the new profiles. -/
theorem Prof.foldUpTo_congr {f g : ℕ → List Profile → List Profile} (h : ∀ m acc, f m acc = g m acc) :
    ∀ (n : ℕ) (acc : List Profile), Prof.foldUpTo f n acc = Prof.foldUpTo g n acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    show f n (Prof.foldUpTo f n acc) = g n (Prof.foldUpTo g n acc)
    rw [ih, h]

/-- Folding with lists put in front commutes with the accumulator. -/
theorem Prof.foldUpTo_append {R : ℕ → List Profile} :
    ∀ (n : ℕ) (acc : List Profile),
      Prof.foldUpTo (fun m acc' => R m ++ acc') n acc = Prof.foldUpTo (fun m acc' => R m ++ acc') n [] ++ acc := by
  intro n
  induction n with
  | zero => intro acc; rfl
  | succ n ih =>
    intro acc
    show R n ++ Prof.foldUpTo (fun m acc' => R m ++ acc') n acc =
      (R n ++ Prof.foldUpTo (fun m acc' => R m ++ acc') n []) ++ acc
    rw [ih, List.append_assoc]

/-- The accumulator of the enumeration only receives the new profiles. -/
theorem Prof.enumAux_spec :
    ∀ (cs : List (ℕ × ℕ)) (k e : ℕ) (need slack : Prof.Six) (p : Profile) (acc : List Profile),
      Prof.enumAux cs k e need slack p acc = Prof.enumAux cs k e need slack p [] ++ acc := by
  intro cs
  induction cs with
  | nil =>
    intro k e need slack p acc
    cases k with
    | zero =>
      simp only [Prof.enumAux]
      split
      · rfl
      · rfl
    | succ k => rfl
  | cons c cs ih =>
    intro k e need slack p acc
    cases k with
    | zero =>
      simp only [Prof.enumAux]
      split
      · rfl
      · rfl
    | succ k =>
      simp only [Prof.enumAux]
      split
      · rw [Prof.foldUpTo_congr (fun m acc' => ih (k + 1 - m) (e - m * c.2) (Prof.lower need c.1 m)
          (Prof.lower slack c.1 m) (Prof.set p c.1 m) acc')]
        rw [Prof.foldUpTo_congr (fun m acc' => ih (k + 1 - m) (e - m * c.2) (Prof.lower need c.1 m)
          (Prof.lower slack c.1 m) (Prof.set p c.1 m) acc')]
        exact Prof.foldUpTo_append _ _
      · rfl

/-- A member of an inner fold is a member of the fold, when the fold is
monotone in the accumulator. -/
theorem Prof.mem_foldUpTo_of_mem {f : ℕ → List Profile → List Profile} {χ : Profile}
    (hmono : ∀ m l, χ ∈ l → χ ∈ f m l) :
    ∀ {n m : ℕ} (acc : List Profile), m < n → χ ∈ f m (Prof.foldUpTo f m acc) →
      χ ∈ Prof.foldUpTo f n acc := by
  intro n
  induction n with
  | zero => intro m _ h; exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
    intro m acc hm h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm'
    · exact hmono _ _ (ih acc hm' h)
    · exact hm' ▸ h

/-- The members of a fold with lists put in front. -/
theorem Prof.mem_foldUpTo {R : ℕ → List Profile} {χ : Profile} :
    ∀ (n : ℕ) (acc : List Profile),
      (χ ∈ Prof.foldUpTo (fun m acc' => R m ++ acc') n acc ↔ (∃ m, m < n ∧ χ ∈ R m) ∨ χ ∈ acc) := by
  intro n
  induction n with
  | zero =>
    intro acc
    simp only [Prof.foldUpTo]
    constructor
    · intro h
      exact Or.inr h
    · rintro (⟨m, hm, _⟩ | h)
      · exact absurd hm (Nat.not_lt_zero m)
      · exact h
  | succ n ih =>
    intro acc
    show χ ∈ R n ++ Prof.foldUpTo (fun m acc' => R m ++ acc') n acc ↔ _
    rw [List.mem_append, ih]
    constructor
    · rintro (h | (⟨m, hm, h⟩ | h))
      · exact Or.inl ⟨n, Nat.lt_succ_self n, h⟩
      · exact Or.inl ⟨m, Nat.lt_succ_of_lt hm, h⟩
      · exact Or.inr h
    · rintro (⟨m, hm, h⟩ | h)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm'
        · exact Or.inr (Or.inl ⟨m, hm', h⟩)
        · exact Or.inl (hm' ▸ h)
      · exact Or.inr (Or.inr h)

/-- The labels of a list at a mark, by a profile. -/
theorem Prof.mem_enum_zero (ν : Profile) (cs : List (ℕ × ℕ)) (acc : List Profile)
    (hc : ∀ c ∈ cs, 2 ≤ c.2 ∧ c.2 ≤ 3) (e : ℕ) (need slack : Prof.Six) (p : Profile)
    (hneed : ∀ a : Fin 6, Prof.get6 need a ≤ Prof.deg cs ν a) (hk : Prof.rcount cs ν = 0)
    (he : e = Prof.rinc cs ν) (hp : ∀ b, (∀ c ∈ cs, c.1 ≠ b) → p b = ν b) (hp0 : ∀ c ∈ cs, p c.1 = 0) :
    ν ∈ Prof.enumAux cs 0 e need slack p acc := by
  have hdeg : ∀ a : Fin 6, Prof.deg cs ν a = 0 := fun a =>
    Nat.le_zero.mp (le_trans (Prof.deg_le_rcount cs ν a) (by rw [hk]))
  have hz : ∀ a : Fin 6, Prof.get6 need a = 0 := fun a => Nat.le_zero.mp (hdeg a ▸ hneed a)
  have hrinc : Prof.rinc cs ν = 0 := by
    have := (Prof.rinc_bounds cs ν hc).2
    omega
  have hd : Prof.done need e = true := Prof.done_eq_true.mpr ⟨hz, by rw [he, hrinc]⟩
  have hnu : ∀ c ∈ cs, ν c.1 = 0 := by
    rw [Prof.rcount, Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Nat.zero_le _)] at hk
    intro c hc'
    exact hk c (List.mem_toFinset.mpr hc')
  have hpe : p = ν := funext fun b => by
    by_cases h : ∃ c ∈ cs, c.1 = b
    · obtain ⟨c, hc', rfl⟩ := h
      rw [hp0 c hc', hnu c hc']
    · rw [hp b (fun c hc' hcb => h ⟨c, hc', hcb⟩)]
  rw [hpe, Prof.enumAux, hd]
  exact List.mem_cons.mpr (Or.inl rfl)

/-- The enumeration is complete: a profile with `k` labels and `e`
incidences on the remaining labels, whose degrees at each mark lie
between the needs and the slacks, is among the profiles put in front of
the accumulator. -/
theorem Prof.mem_enum (ν : Profile) :
    ∀ (cs : List (ℕ × ℕ)), cs.Nodup → (cs.map Prod.fst).Nodup → cs.Pairwise (fun c d => c.2 ≤ d.2) →
    (∀ c ∈ cs, 2 ≤ c.2 ∧ c.2 ≤ 3) →
    (∀ c ∈ cs, ∑ a : Fin 6, (if Prof.hasBit c.1 a then 1 else 0) = c.2) →
    ∀ (k e : ℕ) (need slack : Prof.Six) (p : Profile) (acc : List Profile),
      (∀ a : Fin 6, Prof.get6 need a ≤ Prof.deg cs ν a) →
      (∀ a : Fin 6, Prof.deg cs ν a ≤ Prof.get6 slack a) →
      k = Prof.rcount cs ν → e = Prof.rinc cs ν → (∀ b, (∀ c ∈ cs, c.1 ≠ b) → p b = ν b) →
      (∀ c ∈ cs, p c.1 = 0) → ν ∈ Prof.enumAux cs k e need slack p acc := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ _ _ _ k e need slack p acc hneed _ hk he hp hp0
    cases k with
    | zero =>
      exact Prof.mem_enum_zero ν [] acc (by simp) e need slack p hneed (by simp [Prof.rcount]) he hp hp0
    | succ k =>
      rw [Prof.rcount] at hk
      simp at hk
  | cons c cs ih =>
    intro hnd hmn hsort hc hs k e need slack p acc hneed hslack hk he hp hp0
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
    have hm1 : c.1 ∉ cs.map Prod.fst := (List.nodup_cons.mp hmn).1
    have hm2 : (cs.map Prod.fst).Nodup := (List.nodup_cons.mp hmn).2
    have hcc : c ∉ cs := h1
    obtain ⟨hs1, hs2⟩ := (List.pairwise_cons).mp hsort
    have hc' : ∀ d ∈ cs, 2 ≤ d.2 ∧ d.2 ≤ 3 := fun d hd => hc d (List.mem_cons_of_mem _ hd)
    have hs' : ∀ d ∈ cs, ∑ a : Fin 6, (if Prof.hasBit d.1 a then 1 else 0) = d.2 :=
      fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have hsum : ∀ d ∈ c :: cs, ∑ a : Fin 6, (if Prof.hasBit d.1 a then 1 else 0) = d.2 := by
      intro d hd
      rcases List.mem_cons.mp hd with hd' | hd'
      · exact hd' ▸ hs c (List.mem_cons_self ..)
      · exact hs' d hd'
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      exact Prof.mem_enum_zero ν (c :: cs) acc hc e need slack p hneed (by rw [hk]) he hp hp0
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : k + 1 = ν c.1 + Prof.rcount cs ν := by rw [Prof.rcount_cons hcc] at hk; omega
      have he' : e = c.2 * ν c.1 + Prof.rinc cs ν := by rw [he, Prof.rinc_cons hcc]
      have hb := Prof.rinc_bounds cs ν hc'
      have hcr := Prof.card_le_rinc cs ν c hs1
      -- the state is feasible
      have hf1 : ∀ a : Fin 6, Prof.get6 need a ≤ k + 1 := fun a => by
        rw [hk]
        exact le_trans (hneed a) (Prof.deg_le_rcount (c :: cs) ν a)
      have hf2 : Prof.sum6 need ≤ e := by
        rw [← Prof.sum6_eq, he]
        calc ∑ a : Fin 6, Prof.get6 need a ≤ ∑ a : Fin 6, Prof.deg (c :: cs) ν a :=
          sum_le_sum fun a _ => hneed a
        _ = Prof.rinc (c :: cs) ν := Prof.sum_deg _ _ hsum
      have hf3 : e ≤ Prof.sum6 slack := by
        rw [← Prof.sum6_eq, he, ← Prof.sum_deg _ _ hsum]
        exact sum_le_sum fun a _ => hslack a
      have hf4 : c.2 * (k + 1) ≤ e := by
        rw [hk', he']
        calc c.2 * (ν c.1 + Prof.rcount cs ν) = c.2 * ν c.1 + c.2 * Prof.rcount cs ν := by ring
          _ ≤ c.2 * ν c.1 + Prof.rinc cs ν := by omega
      have hf5 : e ≤ 3 * (k + 1) := by
        have hmul := Nat.mul_le_mul_right (ν c.1) (hc c (List.mem_cons_self ..)).2
        rw [hk', he']
        calc c.2 * ν c.1 + Prof.rinc cs ν ≤ 3 * ν c.1 + 3 * Prof.rcount cs ν := by omega
          _ = 3 * (ν c.1 + Prof.rcount cs ν) := by ring
      have hf : Prof.feasible (k + 1) e need slack c.2 = true :=
        Prof.feasible_eq_true.mpr ⟨hf1, hf2, hf3, hf4, hf5⟩
      -- the multiplicity of the label is within range
      have hm : ν c.1 ≤ Prof.min6 slack c.1 (Nat.min (k + 1) (e / c.2)) := by
        rw [Prof.le_min6]
        intro a
        by_cases ha : Prof.hasBit c.1 a = true
        · rw [ite_eq_left ha]
          have := hslack a
          rw [Prof.deg_cons hcc, ite_eq_left ha] at this
          omega
        · rw [ite_eq_right ha]
          refine Nat.le_min.mpr ⟨by omega, Nat.le_div_iff_mul_le
            (by have := (hc c (List.mem_cons_self ..)).1; omega) |>.mpr ?_⟩
          rw [he', mul_comm (ν c.1) c.2]
          omega
      -- the remaining state satisfies the conditions of the induction
      rw [Prof.enumAux, ite_eq_left hf]
      refine Prof.mem_foldUpTo_of_mem (f := fun m acc' =>
        Prof.enumAux cs (k + 1 - m) (e - m * c.2) (Prof.lower need c.1 m) (Prof.lower slack c.1 m)
          (Prof.set p c.1 m) acc') ?_ acc (n := Prof.min6 slack c.1 (Nat.min (k + 1) (e / c.2)) + 1)
        (m := ν c.1) (by omega) ?_
      · intro m l hl
        rw [Prof.enumAux_spec]
        exact List.mem_append.mpr (Or.inr hl)
      · refine ih h2 hm2 hs2 hc' hs' (k + 1 - ν c.1) (e - ν c.1 * c.2) (Prof.lower need c.1 (ν c.1))
          (Prof.lower slack c.1 (ν c.1)) (Prof.set p c.1 (ν c.1))
          (Prof.foldUpTo (fun m acc' =>
            Prof.enumAux cs (k + 1 - m) (e - m * c.2) (Prof.lower need c.1 m) (Prof.lower slack c.1 m)
              (Prof.set p c.1 m) acc') (ν c.1) acc) ?_ ?_ ?_ ?_ ?_ ?_
        · intro a
          rw [Prof.get6_lower]
          by_cases ha : Prof.hasBit c.1 a = true
          · rw [ite_eq_left ha]
            have := hneed a
            rw [Prof.deg_cons hcc, ite_eq_left ha] at this
            omega
          · rw [ite_eq_right ha]
            have := hneed a
            rw [Prof.deg_cons hcc, ite_eq_right ha] at this
            simpa using this
        · intro a
          rw [Prof.get6_lower]
          by_cases ha : Prof.hasBit c.1 a = true
          · rw [ite_eq_left ha]
            have := hslack a
            rw [Prof.deg_cons hcc, ite_eq_left ha] at this
            omega
          · rw [ite_eq_right ha]
            have := hslack a
            rw [Prof.deg_cons hcc, ite_eq_right ha] at this
            simpa using this
        · rw [hk']
          omega
        · rw [he', mul_comm (ν c.1) c.2]
          omega
        · intro b hb
          by_cases hdc : c.1 = b
          · rw [hdc, Prof.set]
            simp
          · rw [Prof.set, ite_eq_right (fun e => hdc e.symm)]
            refine hp b (fun d hd hdb => ?_)
            rcases List.mem_cons.mp hd with e | e
            · exact hdc (e ▸ hdb)
            · exact hb d e hdb
        · intro d hd
          have hne : d.1 ≠ c.1 := fun e => hm1 (e ▸ List.mem_map_of_mem hd)
          rw [Prof.set, ite_eq_right hne]
          exact hp0 d (List.mem_cons_of_mem _ hd)

/-- Membership in the enumeration when nothing remains: only the profile itself. -/
theorem Prof.mem_enum_zero_iff {cs : List (ℕ × ℕ)} {e : ℕ} {need slack : Prof.Six} {p χ : Profile} :
    χ ∈ Prof.enum cs 0 e need slack p ↔ Prof.done need e = true ∧ χ = p := by
  simp only [Prof.enum]
  rw [Prof.enumAux]
  constructor
  · intro h
    split at h
    · next hd => exact ⟨hd, List.mem_singleton.mp h⟩
    · exact absurd h List.not_mem_nil
  · intro h
    obtain ⟨hd, hχ⟩ := h
    subst hχ
    rw [hd]
    exact List.mem_singleton.mpr rfl

/-- Membership in the enumeration at a label: through the multiplicity of the label. -/
theorem Prof.mem_enum_cons {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} {k e : ℕ}
    {need slack : Prof.Six} {p χ : Profile} (hk : 0 < k)
    (hf : Prof.feasible k e need slack c.2 = true) :
    χ ∈ Prof.enum (c :: cs) k e need slack p ↔
      ∃ m, m < Prof.min6 slack c.1 (Nat.min k (e / c.2)) + 1 ∧
        χ ∈ Prof.enum cs (k - m) (e - m * c.2) (Prof.lower need c.1 m) (Prof.lower slack c.1 m)
          (Prof.set p c.1 m) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Prof.enum]
  rw [Prof.enumAux, ite_eq_left hf, Prof.foldUpTo_congr (fun m acc' =>
      Prof.enumAux_spec cs (k + 1 - m) (e - m * c.2) (Prof.lower need c.1 m) (Prof.lower slack c.1 m)
        (Prof.set p c.1 m) acc'),
    Prof.mem_foldUpTo]
  simp only [List.not_mem_nil, or_false]

/-- A list whose zipped checks all pass has its data for every element. -/
theorem List.all_zip_mem {α β : Type*} {Q : β → α → Bool} :
    ∀ (l : List α) (datas : List β), l.length ≤ datas.length →
      (datas.zip l).all (fun q => Q q.1 q.2) = true → ∀ x ∈ l, ∃ d, d ∈ datas ∧ Q d x = true := by
  intro l
  induction l with
  | nil => intro datas _ _ x hx; exact absurd hx List.not_mem_nil
  | cons y l ih =>
    intro datas hlen hall x hx
    match datas, hlen with
    | [], hlen => simp at hlen
    | d :: datas, hlen =>
      rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
      obtain ⟨hd, hall⟩ := hall
      have hlen' : l.length ≤ datas.length := by simpa [List.length_cons] using hlen
      rcases List.mem_cons.mp hx with hx' | hx'
      · exact ⟨d, List.mem_cons_self .., hx' ▸ hd⟩
      · obtain ⟨d', hd', hQ⟩ := ih datas hlen' hall x hx'
        exact ⟨d', List.mem_cons_of_mem _ hd', hQ⟩

/-- The lists of `n` numbers at most `b` with sum `s`, in lexicographic order. -/
def Vec.enum : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | n + 1, s, b =>
      (List.range (Nat.min b s + 1)).flatMap fun h => (Vec.enum n (s - h) b).map (h :: ·)

/-- The lists of `Vec.enum` that do not increase. -/
def Vec.sorted (s : ℕ) : List (List ℕ) :=
  (Vec.enum 6 s 4).filter fun v => v.Pairwise fun x y => decide (y ≤ x)

/-- The number at a mark in a list of six numbers. -/
def Vec.get (v : List ℕ) (a : Fin 6) : ℕ := v.getD (a : ℕ) 0

/-- Every list of `n` numbers at most `b` with sum `s` is enumerated. -/
theorem Vec.mem_enum : ∀ (v : List ℕ) (n s b : ℕ), v.length = n → v.sum = s → (∀ x ∈ v, x ≤ b) →
    v ∈ Vec.enum n s b := by
  intro v
  induction v with
  | nil =>
    intro n s b h0 hs _
    cases n with
    | zero =>
      have h0' : s = 0 := by simpa using hs.symm
      subst h0'
      exact List.mem_singleton.mpr rfl
    | succ => simp at h0
  | cons h t ih =>
    intro n s b h0 hs hb
    cases n with
    | zero => simp at h0
    | succ n =>
      have hl : t.length = n := by simpa [List.length_cons] using h0
      have hhs : h + t.sum = s := by simpa [List.sum_cons] using hs
      have hb' : ∀ x ∈ t, x ≤ b := fun x hx => hb x (List.mem_cons_of_mem _ hx)
      have htn : 0 ≤ t.sum := List.sum_nonneg (fun x _ => Nat.zero_le x)
      have hmem : h ∈ List.range (Nat.min b s + 1) := by
        rw [List.mem_range, Nat.lt_succ_iff, Nat.le_min]
        exact ⟨hb h (List.mem_cons_self ..), by omega⟩
      have hrec := ih n (s - h) b hl (by omega) hb'
      rw [Vec.enum]
      refine List.mem_flatMap.mpr ⟨h, hmem, ?_⟩
      rw [List.mem_map]
      exact ⟨t, hrec, rfl⟩

/-- Every list of six numbers at most four with sum `s` that does not increase is sorted. -/
theorem Vec.mem_sorted {v : List ℕ} (h0 : v.length = 6) (hs : v.sum = s) (hb : ∀ x ∈ v, x ≤ 4)
    (hpair : v.Pairwise (· ≥ ·)) : v ∈ Vec.sorted s := by
  unfold Vec.sorted
  rw [List.mem_filter]
  refine ⟨Vec.mem_enum v 6 s 4 h0 hs hb, ?_⟩
  simpa only [decide_eq_true_eq] using hpair

end Erdos151
