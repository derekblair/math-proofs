import MathProofs.Erdos151.RamseySilentTrees

/-! The multigraphs of double labels. A multigraph on the marks is a
symymmetric multiplicity without loops. The doubles of a labeling at
six blanks, twenty singletons and thirty-six incidences form a
multigraph whose degrees are the shortfalls of the six rows from six
entries. The multigraphs with degrees 2, 2, 3, 3, 3 and 3 are
enumerated by choosing the multiplicity of one pair of marks after
another, and the enumeration is complete: every multigraph with these
degrees is in the list. -/
open Finset

namespace Erdos151

/-- A multigraph on the marks: symmetric, without loops. -/
structure Multi (ν : Fin 6 → Fin 6 → ℕ) : Prop where
  /-- The multiplicity does not depend on the order of the marks. -/
  symm : ∀ a b, ν a b = ν b a
  /-- No loop at a mark. -/
  loop : ∀ a, ν a a = 0

/-- The degree of one mark. -/
def Multi.deg (ν : Fin 6 → Fin 6 → ℕ) (a : Fin 6) : ℕ := ∑ b, ν a b

/-- The pairs of distinct marks, the smaller first. -/
def Multi.pairs : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun a => ((List.finRange 6).filter fun b => a < b).map fun b => (a, b)

/-- Set the multiplicity of one pair of marks, in both orders. -/
def Multi.set (ν : Fin 6 → Fin 6 → ℕ) (p : Fin 6 × Fin 6) (m : ℕ) : Fin 6 → Fin 6 → ℕ :=
  fun a b => if (a, b) = p ∨ (b, a) = p then m else ν a b

/-- The multigraphs on the pairs of `ps` with the degrees `left`. The
multiplicity of the first pair runs from zero to the smaller remaining
degree of its two marks, and nothing may remain at the end. -/
def Multi.enum : (ps : List (Fin 6 × Fin 6)) → (left : Fin 6 → ℕ) → List (Fin 6 → Fin 6 → ℕ)
  | [], left => if ∀ a, left a = 0 then [fun _ _ => 0] else []
  | p :: ps, left =>
      (List.range (Nat.min (left p.1) (left p.2) + 1)).flatMap fun m =>
        (Multi.enum ps (fun a => if a = p.1 ∨ a = p.2 then left a - m else left a)).map
          fun ν => Multi.set ν p m

/-- The degrees of the doubles at six blanks, twenty singletons and
thirty-six incidences: the two rows with four private vertices fall
short by two, the others by three. -/
def Multi.six : Fin 6 → ℕ := ![2, 2, 3, 3, 3, 3]

/-- The multigraphs with these degrees. -/
def Multi.all : List (Fin 6 → Fin 6 → ℕ) := Multi.enum Multi.pairs Multi.six

/-- The encoding of a multigraph on a list of pairs: the multiplicities
as base four digits, least significant first. -/
def Multi.encodeList : List (Fin 6 × Fin 6) → (Fin 6 → Fin 6 → ℕ) → ℕ
  | [], _ => 0
  | p :: ps, ν => ν p.1 p.2 + 4 * Multi.encodeList ps ν

/-- The encoding of a multigraph: its upper triangle. -/
def Multi.encode (ν : Fin 6 → Fin 6 → ℕ) : ℕ := Multi.encodeList Multi.pairs ν

/-- The multigraph of double labels of a configuration. -/
def Config.mult (cfg : Config) (a b : Fin 6) : ℕ :=
  if a = b then 0 else (cfg.doubles.filter (· = {a, b})).length

/-- The standard labels: the blank and the six singletons. -/
def Config.standard : List (Finset (Fin 6)) := [(∅ : Finset (Fin 6)), {0}, {1}, {2}, {3}, {4}, {5}]

/-- A configuration lists every standard label, lists no label twice,
and every other label is one of its double labels. -/
def Config.plain (cfg : Config) : Prop :=
  cfg.labels.Nodup ∧ (∀ c ∈ Config.standard, c ∈ cfg.labels) ∧
    (∀ c ∈ cfg.labels, c ∈ Config.standard ∨ (c.card = 2 ∧ c ∈ cfg.doubles))

theorem Multi.set_symm {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) (p : Fin 6 × Fin 6) (m : ℕ)
    (a b : Fin 6) : Multi.set ν p m a b = Multi.set ν p m b a := by
  unfold Multi.set
  simp only [or_comm]
  rw [h.symm]

theorem Multi.set_loop {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) {p : Fin 6 × Fin 6} (hp : p.1 ≠ p.2)
    (m : ℕ) (a : Fin 6) : Multi.set ν p m a a = 0 := by
  unfold Multi.set
  rw [ite_eq_right]
  · exact h.loop a
  · rintro (e | e)
    · exact hp ((Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2)
    · exact hp ((Prod.mk.inj e).1.symm.trans (Prod.mk.inj e).2)

theorem Multi.set_multi {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) {p : Fin 6 × Fin 6}
    (hp : p.1 ≠ p.2) (m : ℕ) : Multi (Multi.set ν p m) :=
  ⟨Multi.set_symm h p m, Multi.set_loop h hp m⟩

/-- Setting an entry adds it to the degree of each of its two marks. -/
theorem Multi.deg_set (ν : Fin 6 → Fin 6 → ℕ) {p : Fin 6 × Fin 6} (hp : p.1 ≠ p.2) (m : ℕ)
    (a : Fin 6) :
    ∑ b, Multi.set ν p m a b = (if a = p.1 ∨ a = p.2 then m else 0) + ∑ b, Multi.set ν p 0 a b := by
  have e (b) : Multi.set ν p m a b =
      (if (a, b) = p ∨ (b, a) = p then m else 0) + Multi.set ν p 0 a b := by
    unfold Multi.set
    by_cases h : (a, b) = p ∨ (b, a) = p
    · simp only [ite_eq_left h, add_zero]
    · simp only [ite_eq_right h, zero_add]
  rw [sum_congr rfl (fun b _ => e b), sum_add_distrib]
  have key : ∑ b, (if (a, b) = p ∨ (b, a) = p then m else 0) = if a = p.1 ∨ a = p.2 then m else 0 := by
    by_cases h1 : a = p.1
    · subst h1
      have e2 : ∑ b, (if (p.1, b) = p ∨ (b, p.1) = p then m else 0) =
          ∑ b, (if b = p.2 then m else 0) := by
        apply sum_congr rfl
        intro b _
        by_cases h2 : b = p.2
        · rw [ite_eq_left h2, ite_eq_left (Or.inl (congrArg₂ Prod.mk rfl h2))]
        · rw [ite_eq_right h2, ite_eq_right]
          rintro (e | e)
          · exact h2 (Prod.mk.inj e).2
          · exact hp (Prod.mk.inj e).2
      rw [ite_eq_left (Or.inl rfl), e2, Finset.sum_ite_eq']
      simp
    · by_cases h2 : a = p.2
      · subst h2
        have e2 : ∑ b, (if (p.2, b) = p ∨ (b, p.2) = p then m else 0) =
            ∑ b, (if b = p.1 then m else 0) := by
          apply sum_congr rfl
          intro b _
          by_cases h3 : b = p.1
          · rw [ite_eq_left h3, ite_eq_left (Or.inr (congrArg₂ Prod.mk h3 rfl))]
          · rw [ite_eq_right h3, ite_eq_right]
            rintro (e | e)
            · exact hp (Prod.mk.inj e).1.symm
            · exact h3 (Prod.mk.inj e).1
        rw [ite_eq_left (Or.inr rfl), e2, Finset.sum_ite_eq']
        simp
      · rw [ite_eq_right (Or.rec h1 h2)]
        rw [sum_eq_zero]
        intro b _
        rw [ite_eq_right]
        rintro (e | e)
        · exact h1 (Prod.mk.inj e).1
        · exact h2 (Prod.mk.inj e).2
  rw [key]

/-- Setting an entry to its present value changes nothing. -/
theorem Multi.set_self {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) (p : Fin 6 × Fin 6) :
    Multi.set ν p (ν p.1 p.2) = ν := by
  funext a b
  unfold Multi.set
  by_cases c : (a, b) = p ∨ (b, a) = p
  · rw [ite_eq_left c]
    rcases c with e | e
    · rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    · rw [h.symm, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  · simp only [ite_eq_right c]

/-- Setting an entry back to its value changes nothing. -/
theorem Multi.set_set {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) (p : Fin 6 × Fin 6) :
    Multi.set (Multi.set ν p 0) p (ν p.1 p.2) = ν := by
  have e : Multi.set (Multi.set ν p 0) p (ν p.1 p.2) = Multi.set ν p (ν p.1 p.2) := by
    funext a b
    unfold Multi.set
    by_cases c : (a, b) = p ∨ (b, a) = p
    · simp only [ite_eq_left c]
    · simp only [ite_eq_right c]
  rw [e]
  exact Multi.set_self h p

/-- The enumeration is complete: every multigraph with the degrees
`left`, carried by the pairs of `ps`, is in the list. -/
theorem Multi.mem_enum : ∀ (ps : List (Fin 6 × Fin 6)) (ν : Fin 6 → Fin 6 → ℕ), Multi ν →
    ∀ (left : Fin 6 → ℕ), (∀ p ∈ ps, p.1 ≠ p.2) → ps.Nodup →
      (∀ a b, (a, b) ∉ ps → (b, a) ∉ ps → ν a b = 0) →
      (∀ a, ∑ b, ν a b = left a) → ν ∈ Multi.enum ps left := by
  intro ps
  induction ps with
  | nil =>
    intro ν h left _ _ vanish deg
    have z : ν = fun _ _ => 0 := funext fun a => funext fun b => vanish a b (by simp) (by simp)
    have hz : ∀ a, left a = 0 := by
      intro a
      have := deg a
      rw [z] at this
      simp only [Finset.sum_const_zero] at this
      exact this.symm
    rw [z]
    show (fun _ _ => (0 : ℕ)) ∈ Multi.enum [] left
    rw [Multi.enum, ite_eq_left hz]
    exact List.mem_singleton.mpr rfl
  | cons p ps ih =>
    intro ν h left hne hnd vanish deg
    have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
    have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
    have m_le (c : Fin 6) (hc : c = p.1 ∨ c = p.2) : ν p.1 p.2 ≤ left c := by
      rcases hc with rfl | rfl
      · have := single_le_sum (f := fun b => (ν p.1 b : ℕ)) (fun b _ => Nat.zero_le _) (mem_univ p.2)
        rw [← deg p.1]
        exact this
      · have := single_le_sum (f := fun b => (ν p.2 b : ℕ)) (fun b _ => Nat.zero_le _) (mem_univ p.1)
        rw [← deg p.2, h.symm]
        exact this
    have hmem : ν p.1 p.2 ∈ List.range (Nat.min (left p.1) (left p.2) + 1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_min.mpr ⟨m_le p.1 (Or.inl rfl), m_le p.2 (Or.inr rfl)⟩))
    have notmem (x y : Fin 6) (hxy : ¬ (x, y) = p) : (x, y) ∉ ps → (x, y) ∉ p :: ps := by
      intro h1 hm
      rcases List.mem_cons.mp hm with e | e
      · exact hxy e
      · exact h1 e
    have hvanish' : ∀ a b, (a, b) ∉ ps → (b, a) ∉ ps → Multi.set ν p 0 a b = 0 := by
      intro a b h1 h2
      unfold Multi.set
      by_cases c : (a, b) = p ∨ (b, a) = p
      · rw [ite_eq_left c]
      · rw [ite_eq_right c]
        exact vanish a b (notmem a b (fun e => c (Or.inl e)) h1)
          (notmem b a (fun e => c (Or.inr e)) h2)
    have hdeg' : ∀ a, ∑ b, Multi.set ν p 0 a b =
        if a = p.1 ∨ a = p.2 then left a - ν p.1 p.2 else left a := by
      intro a
      have := Multi.deg_set ν hp (ν p.1 p.2) a
      rw [Multi.set_self h p, deg a] at this
      by_cases ha : a = p.1 ∨ a = p.2
      · rw [ite_eq_left ha] at this ⊢
        omega
      · rw [ite_eq_right ha] at this ⊢
        omega
    have hm := ih (Multi.set ν p 0) (Multi.set_multi h hp 0)
      (fun a => if a = p.1 ∨ a = p.2 then left a - ν p.1 p.2 else left a)
      (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hnd' hvanish' hdeg'
    apply List.mem_flatMap.mpr
    exact ⟨ν p.1 p.2, hmem, List.mem_map.mpr ⟨Multi.set ν p 0, hm, Multi.set_set h p⟩⟩

/-- Every pair of `Multi.pairs` has two distinct marks. -/
theorem Multi.pairs_ne : ∀ p ∈ Multi.pairs, p.1 ≠ p.2 := by
  decide

/-- The pairs are listed once. -/
theorem Multi.pairs_nodup : Multi.pairs.Nodup := by
  decide

/-- The pair of two marks in increasing order is in `Multi.pairs`. -/
theorem Multi.mem_pairs {a b : Fin 6} (h : a < b) : (a, b) ∈ Multi.pairs := by
  simp only [Multi.pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq]
  exact ⟨a, trivial, b, ⟨⟨trivial, h⟩, rfl⟩⟩

/-- Every symmetric function without loops vanishes outside `Multi.pairs`. -/
theorem Multi.vanish_pairs {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) :
    ∀ a b, (a, b) ∉ Multi.pairs → (b, a) ∉ Multi.pairs → ν a b = 0 := by
  intro a b h1 h2
  by_cases hab : a < b
  · exact absurd (Multi.mem_pairs hab) h1
  · by_cases hba : b < a
    · exact absurd (Multi.mem_pairs hba) h2
    · have : a = b := by omega
      subst this
      exact h.loop a

/-- Every multigraph with the degrees of the doubles is in `Multi.all`. -/
theorem Multi.mem_all {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) (hd : ∀ a, Multi.deg ν a = Multi.six a) :
    ν ∈ Multi.all := by
  refine Multi.mem_enum Multi.pairs ν h Multi.six Multi.pairs_ne Multi.pairs_nodup
    (Multi.vanish_pairs h) ?_
  intro a
  exact hd a

end Erdos151
