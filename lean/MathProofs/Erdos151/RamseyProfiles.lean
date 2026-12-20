import MathProofs.Erdos151.RamseyClassRows

/-! Profiles of the labels of two or three marks, and their enumeration.

A profile gives the number of residual vertices carrying each label of
two or three marks. The labels are listed by size and then
lexicographically. `Prof.enum` lists the profiles with a given number
of labels and incidences whose degrees lie in windows: the multiplicity
of one label is chosen after those of the earlier labels, and the search
stops at a state that cannot be completed, because a mark needs more
labels than remain, the needs exceed the remaining incidences, the
remaining incidences do not fit in the remaining slack, or they do not
match the number of remaining labels. The enumeration is complete
(`Prof.mem_enum`). The sorted vectors of private-group sizes are
enumerated in the same way (`Vec.mem_sorted`). -/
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

/-- Lower the numbers at the marks of a label. -/
def Prof.lower (d : Prof.Six) (c : Finset (Fin 6)) (m : ℕ) : Prof.Six :=
  (if (0 : Fin 6) ∈ c then d.1 - m else d.1, if (1 : Fin 6) ∈ c then d.2.1 - m else d.2.1,
    if (2 : Fin 6) ∈ c then d.2.2.1 - m else d.2.2.1,
    if (3 : Fin 6) ∈ c then d.2.2.2.1 - m else d.2.2.2.1,
    if (4 : Fin 6) ∈ c then d.2.2.2.2.1 - m else d.2.2.2.2.1,
    if (5 : Fin 6) ∈ c then d.2.2.2.2.2 - m else d.2.2.2.2.2)

theorem Prof.get6_lower (d : Prof.Six) (c : Finset (Fin 6)) (m : ℕ) (a : Fin 6) :
    Prof.get6 (Prof.lower d c m) a = if a ∈ c then Prof.get6 d a - m else Prof.get6 d a := by
  fin_cases a <;> simp [Prof.lower, Prof.get6]

/-- The smallest number at the marks of a label, below a bound. -/
def Prof.min6 (d : Prof.Six) (c : Finset (Fin 6)) (k : ℕ) : ℕ :=
  ((List.finRange 6).filter fun a => decide (a ∈ c)).foldl (fun b a => Nat.min b (Prof.get6 d a)) k

theorem Prof.le_foldl_min (f : Fin 6 → ℕ) (m : ℕ) :
    ∀ (l : List (Fin 6)) (k : ℕ), m ≤ l.foldl (fun b a => Nat.min b (f a)) k ↔ m ≤ k ∧ ∀ a ∈ l, m ≤ f a := by
  intro l
  induction l with
  | nil =>
    intro k
    exact ⟨fun h => ⟨h, fun a ha => absurd ha List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    intro k
    rw [List.foldl_cons]
    constructor
    · intro h
      have h' := (ih (Nat.min k (f a))).mp h
      have h1 := (Nat.le_min.mp h'.1).1
      have h2 := (Nat.le_min.mp h'.1).2
      refine ⟨h1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h2
      · exact h'.2 b hb
    · intro h
      apply (ih (Nat.min k (f a))).mpr
      exact ⟨Nat.le_min.mpr ⟨h.1, h.2 a (List.mem_cons_self ..)⟩,
        fun b hb => h.2 b (List.mem_cons_of_mem _ hb)⟩

theorem Prof.le_min6 {d : Prof.Six} {c : Finset (Fin 6)} {k m : ℕ} :
    m ≤ Prof.min6 d c k ↔ m ≤ k ∧ ∀ a ∈ c, m ≤ Prof.get6 d a := by
  unfold Prof.min6
  rw [Prof.le_foldl_min]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    exact h2 a (List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ha⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha => ?_⟩
    exact h2 a (of_decide_eq_true (List.mem_filter.mp ha).2)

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

/-- The conditions under which a state can still be completed. -/
def Prof.feasible (k e : ℕ) (need slack : Prof.Six) (card : ℕ) : Bool :=
  decide (∀ a : Fin 6, Prof.get6 need a ≤ k) && decide (Prof.sum6 need ≤ e) &&
    decide (e ≤ Prof.sum6 slack) && decide (card * k ≤ e ∧ e ≤ 3 * k)

theorem Prof.feasible_eq_true {k e : ℕ} {need slack : Prof.Six} {card : ℕ} :
    Prof.feasible k e need slack card = true ↔
      (∀ a : Fin 6, Prof.get6 need a ≤ k) ∧ Prof.sum6 need ≤ e ∧ e ≤ Prof.sum6 slack ∧
        card * k ≤ e ∧ e ≤ 3 * k := by
  unfold Prof.feasible
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- A profile gives the number of vertices carrying each label. -/
abbrev Profile := Finset (Fin 6) → ℕ

/-- Set the multiplicity of one label. -/
def Prof.set (p : Profile) (c : Finset (Fin 6)) (m : ℕ) : Profile := fun d => if d = c then m else p d

/-- The profiles on the remaining labels: `k` labels and `e` incidences
remain, `need` is how many more labels each mark needs and `slack` how
many more it may receive, and `p` gives the multiplicities so far. -/
def Prof.enum : List (Finset (Fin 6)) → ℕ → ℕ → Prof.Six → Prof.Six → Profile → List Profile
  | _, 0, e, need, _, p => if Prof.done need e then [p] else []
  | [], _, _, _, _, _ => []
  | c :: cs, k + 1, e, need, slack, p =>
      if Prof.feasible (k + 1) e need slack c.card then
        (List.range (Prof.min6 slack c (Nat.min (k + 1) (e / c.card)) + 1)).flatMap fun m =>
          Prof.enum cs (k + 1 - m) (e - m * c.card) (Prof.lower need c m) (Prof.lower slack c m)
            (Prof.set p c m)
      else []

/-- The singletons. -/
def Prof.singles : List (Finset (Fin 6)) := (List.finRange 6).map fun a : Fin 6 => ({a} : Finset (Fin 6))

/-- Extend every set of a list by one larger mark. -/
def Prof.extend (ls : List (Finset (Fin 6))) : List (Finset (Fin 6)) :=
  ls.flatMap fun c =>
    ((List.finRange 6).filter fun b : Fin 6 => c.sup id < b).map fun b : Fin 6 => insert b c

/-- The labels of two or three marks: by size, then lexicographically. -/
def Prof.labs : List (Finset (Fin 6)) :=
  Prof.extend Prof.singles ++ Prof.extend (Prof.extend Prof.singles)

/-- The labels of a list at a mark, by a profile. -/
def Prof.deg (cs : List (Finset (Fin 6))) (ν : Profile) (a : Fin 6) : ℕ :=
  ∑ c ∈ cs.toFinset, if a ∈ c then ν c else 0

/-- The number of labels of a list, by a profile. -/
def Prof.rcount (cs : List (Finset (Fin 6))) (ν : Profile) : ℕ := ∑ c ∈ cs.toFinset, ν c

/-- The incidences of the labels of a list, by a profile. -/
def Prof.rinc (cs : List (Finset (Fin 6))) (ν : Profile) : ℕ := ∑ c ∈ cs.toFinset, c.card * ν c

theorem Prof.deg_cons {c : Finset (Fin 6)} {cs : List (Finset (Fin 6))} (hc : c ∉ cs) (ν : Profile)
    (a : Fin 6) : Prof.deg (c :: cs) ν a = (if a ∈ c then ν c else 0) + Prof.deg cs ν a := by
  unfold Prof.deg
  rw [List.toFinset_cons, sum_insert (by simpa using hc)]

theorem Prof.rcount_cons {c : Finset (Fin 6)} {cs : List (Finset (Fin 6))} (hc : c ∉ cs) (ν : Profile) :
    Prof.rcount (c :: cs) ν = ν c + Prof.rcount cs ν := by
  unfold Prof.rcount
  rw [List.toFinset_cons, sum_insert (by simpa using hc)]

theorem Prof.rinc_cons {c : Finset (Fin 6)} {cs : List (Finset (Fin 6))} (hc : c ∉ cs) (ν : Profile) :
    Prof.rinc (c :: cs) ν = c.card * ν c + Prof.rinc cs ν := by
  unfold Prof.rinc
  rw [List.toFinset_cons, sum_insert (by simpa using hc)]

theorem Prof.deg_le_rcount (cs : List (Finset (Fin 6))) (ν : Profile) (a : Fin 6) :
    Prof.deg cs ν a ≤ Prof.rcount cs ν := by
  unfold Prof.deg Prof.rcount
  apply sum_le_sum
  intro c mc
  have h1 : (if a ∈ c then ν c else 0) ≤ 1 * ν c := by split <;> simp
  calc (if a ∈ c then ν c else 0) ≤ 1 * ν c := h1
    _ = ν c := one_mul _

/-- The incidences of a list of labels are the degrees at all marks. -/
theorem Prof.sum_deg (cs : List (Finset (Fin 6))) (ν : Profile) :
    ∑ a : Fin 6, Prof.deg cs ν a = Prof.rinc cs ν := by
  unfold Prof.deg Prof.rinc
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  calc ∑ a : Fin 6, (if a ∈ c then ν c else 0)
      = ∑ a ∈ (univ : Finset (Fin 6)).filter (fun a => a ∈ c), ν c := (Finset.sum_filter _ _).symm
    _ = ∑ a ∈ c, ν c := by
      congr 1
      ext a
      simp
    _ = c.card * ν c := by rw [sum_const, smul_eq_mul]

/-- The incidences of a list of labels of two or three marks. -/
theorem Prof.rinc_bounds (cs : List (Finset (Fin 6))) (ν : Profile)
    (hc : ∀ c ∈ cs, 2 ≤ c.card ∧ c.card ≤ 3) :
    2 * Prof.rcount cs ν ≤ Prof.rinc cs ν ∧ Prof.rinc cs ν ≤ 3 * Prof.rcount cs ν := by
  unfold Prof.rinc Prof.rcount
  constructor
  · rw [Finset.mul_sum]
    apply sum_le_sum
    intro c mc
    exact Nat.mul_le_mul ((hc c (List.mem_toFinset.mp mc)).1) (le_refl _)
  · calc ∑ c ∈ cs.toFinset, c.card * ν c ≤ ∑ c ∈ cs.toFinset, 3 * ν c :=
      sum_le_sum fun c mc => Nat.mul_le_mul ((hc c (List.mem_toFinset.mp mc)).2) (le_refl _)
    _ = 3 * ∑ c ∈ cs.toFinset, ν c := by rw [Finset.mul_sum]

/-- The labels of two or three marks are listed once. -/
theorem Prof.labs_nodup : Prof.labs.Nodup := by decide +kernel

/-- They are listed by size. -/
theorem Prof.labs_pairwise : Prof.labs.Pairwise (fun c d => c.card ≤ d.card) := by
  rw [List.pairwise_iff_get]
  decide +kernel

/-- The size of a label bounds the sizes of a list that lists it first. -/
theorem Prof.card_le_rinc (cs : List (Finset (Fin 6))) (ν : Profile) (c : Finset (Fin 6))
    (h : ∀ d ∈ cs, c.card ≤ d.card) : c.card * Prof.rcount cs ν ≤ Prof.rinc cs ν := by
  unfold Prof.rcount Prof.rinc
  rw [Finset.mul_sum]
  exact sum_le_sum fun d md => Nat.mul_le_mul_right _ (h d (List.mem_toFinset.mp md))

/-- Their sizes. -/
theorem Prof.labs_card : ∀ c ∈ Prof.labs, 2 ≤ c.card ∧ c.card ≤ 3 := by decide +kernel

/-- Every label of two or three marks is listed. -/
theorem Prof.mem_labs : ∀ c : Finset (Fin 6), c.card = 2 ∨ c.card = 3 → c ∈ Prof.labs := by
  decide +kernel

/-- Nothing left: the profile itself is listed. -/
theorem Prof.mem_enum_zero (ν : Profile) (cs : List (Finset (Fin 6)))
    (hc : ∀ c ∈ cs, 2 ≤ c.card ∧ c.card ≤ 3) (e : ℕ) (need slack : Prof.Six) (p : Profile)
    (hneed : ∀ a : Fin 6, Prof.get6 need a ≤ Prof.deg cs ν a) (hk : Prof.rcount cs ν = 0)
    (he : e = Prof.rinc cs ν) (hp : ∀ d, d ∉ cs → p d = ν d) (hp0 : ∀ d ∈ cs, p d = 0) :
    ν ∈ Prof.enum cs 0 e need slack p := by
  have hdeg : ∀ a : Fin 6, Prof.deg cs ν a = 0 := fun a =>
    Nat.le_zero.mp (le_trans (Prof.deg_le_rcount cs ν a) (by rw [hk]))
  have hz : ∀ a : Fin 6, Prof.get6 need a = 0 := fun a => Nat.le_zero.mp (hdeg a ▸ hneed a)
  have hrinc : Prof.rinc cs ν = 0 := by
    have := (Prof.rinc_bounds cs ν hc).2
    omega
  have hd : Prof.done need e = true := Prof.done_eq_true.mpr ⟨hz, by rw [he, hrinc]⟩
  have hnu : ∀ d ∈ cs, ν d = 0 := by
    rw [Prof.rcount, Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Nat.zero_le _)] at hk
    intro d hd'
    exact hk d (List.mem_toFinset.mpr hd')
  have hpe : p = ν := funext fun d => by
    by_cases h : d ∈ cs
    · rw [hp0 d h, hnu d h]
    · exact hp d h
  rw [hpe, Prof.enum, hd]
  exact List.mem_singleton.mpr rfl

/-- The enumeration is complete: a profile with `k` labels and `e`
incidences on the remaining labels, whose degrees at each mark lie
between the needs and the slacks, is completed by one of the profiles of
the list. -/
theorem Prof.mem_enum (ν : Profile) :
    ∀ (cs : List (Finset (Fin 6))), cs.Nodup → cs.Pairwise (fun c d => c.card ≤ d.card) →
    (∀ c ∈ cs, 2 ≤ c.card ∧ c.card ≤ 3) →
    ∀ (k e : ℕ) (need slack : Prof.Six) (p : Profile),
      (∀ a : Fin 6, Prof.get6 need a ≤ Prof.deg cs ν a) →
      (∀ a : Fin 6, Prof.deg cs ν a ≤ Prof.get6 slack a) →
      k = Prof.rcount cs ν → e = Prof.rinc cs ν → (∀ d, d ∉ cs → p d = ν d) →
      (∀ d ∈ cs, p d = 0) → ν ∈ Prof.enum cs k e need slack p := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ hc k e need slack p hneed _ hk he hp hp0
    have hk0 : k = 0 := by rw [hk]; simp [Prof.rcount]
    subst hk0
    exact Prof.mem_enum_zero ν [] hc e need slack p hneed (by simp [Prof.rcount]) he hp hp0
  | cons c cs ih =>
    intro hnd hsort hc k e need slack p hneed hslack hk he hp hp0
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
    have hcc : c ∉ cs := h1
    obtain ⟨hs1, hs2⟩ := (List.pairwise_cons).mp hsort
    have hc' : ∀ d ∈ cs, 2 ≤ d.card ∧ d.card ≤ 3 := fun d hd => hc d (List.mem_cons_of_mem _ hd)
    have hccard := hc c (List.mem_cons_self ..)
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      exact Prof.mem_enum_zero ν (c :: cs) hc e need slack p hneed (by rw [hk]) he hp hp0
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : k + 1 = ν c + Prof.rcount cs ν := by rw [Prof.rcount_cons hcc] at hk; omega
      have hcr := Prof.card_le_rinc cs ν c hs1
      have he' : e = c.card * ν c + Prof.rinc cs ν := by rw [he, Prof.rinc_cons hcc]
      have hb := Prof.rinc_bounds cs ν hc'
      -- the state is feasible
      have hf1 : ∀ a : Fin 6, Prof.get6 need a ≤ k + 1 := fun a => by
        rw [hk]
        exact le_trans (hneed a) (Prof.deg_le_rcount (c :: cs) ν a)
      have hf2 : Prof.sum6 need ≤ e := by
        rw [← Prof.sum6_eq, he]
        calc ∑ a : Fin 6, Prof.get6 need a ≤ ∑ a : Fin 6, Prof.deg (c :: cs) ν a :=
          sum_le_sum fun a _ => hneed a
        _ = Prof.rinc (c :: cs) ν := Prof.sum_deg _ _
      have hf3 : e ≤ Prof.sum6 slack := by
        rw [← Prof.sum6_eq, he, ← Prof.sum_deg]
        exact sum_le_sum fun a _ => hslack a
      have hf4 : c.card * (k + 1) ≤ e := by
        rw [hk', he']
        calc c.card * (ν c + Prof.rcount cs ν) = c.card * ν c + c.card * Prof.rcount cs ν := by ring
          _ ≤ c.card * ν c + Prof.rinc cs ν := by omega
      have hf5 : e ≤ 3 * (k + 1) := by
        have h3c := hb.2
        have hmul := Nat.mul_le_mul_right (ν c) hccard.2
        rw [hk', he']
        calc c.card * ν c + Prof.rinc cs ν ≤ 3 * ν c + 3 * Prof.rcount cs ν := by omega
          _ = 3 * (ν c + Prof.rcount cs ν) := by ring
      have hf : Prof.feasible (k + 1) e need slack c.card = true :=
        Prof.feasible_eq_true.mpr ⟨hf1, hf2, hf3, hf4, hf5⟩
      -- the multiplicity of the label is within range
      have hm : ν c ≤ Prof.min6 slack c (Nat.min (k + 1) (e / c.card)) := by
        rw [Prof.le_min6]
        refine ⟨Nat.le_min.mpr ⟨by omega, Nat.le_div_iff_mul_le (by have := hccard.1; omega) |>.mpr ?_⟩,
          fun a ha => ?_⟩
        · rw [he', mul_comm (ν c) c.card]
          omega
        · have := hslack a
          rw [Prof.deg_cons hcc, ite_eq_left ha] at this
          omega
      -- the remaining state satisfies the conditions of the induction
      have hrec := ih h2 hs2 hc' (k + 1 - ν c) (e - ν c * c.card) (Prof.lower need c (ν c))
        (Prof.lower slack c (ν c)) (Prof.set p c (ν c)) ?_ ?_ ?_ ?_ ?_ ?_
      -- the profile is listed through its multiplicity at the first label
      · rw [Prof.enum, ite_eq_left hf]
        exact List.mem_flatMap.mpr ⟨ν c, List.mem_range.mpr (by omega), hrec⟩
      · intro a
        rw [Prof.get6_lower]
        by_cases ha : a ∈ c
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
        by_cases ha : a ∈ c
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
      · rw [he', mul_comm (ν c) c.card]
        omega
      · intro d hd
        by_cases hdc : d = c
        · rw [hdc, Prof.set, ite_eq_left rfl]
        · rw [Prof.set, ite_eq_right hdc]
          refine hp d (fun h => ?_)
          rcases List.mem_cons.mp h with hdc' | h'
          · exact hdc hdc'
          · exact hd h'
      · intro d hd
        rw [Prof.set, ite_eq_right (fun h => by rw [h] at hd; exact hcc hd)]
        exact hp0 d (List.mem_cons_of_mem _ hd)

/-- The lists of `n` numbers at most `b` with sum `s`, in lexicographic order. -/
def Vec.enum : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | n + 1, s, b =>
      (List.range (Nat.min b s + 1)).flatMap fun h => (Vec.enum n (s - h) b).map (h :: ·)

/-- The lists of `Vec.enum` that do not increase. -/
def Vec.sorted (s : ℕ) : List (List ℕ) :=
  (Vec.enum 6 s 4).filter fun v => v.Pairwise fun x y => decide (y ≤ x)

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
