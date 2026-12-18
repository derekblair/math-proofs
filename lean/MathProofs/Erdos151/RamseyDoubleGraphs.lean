import MathProofs.Erdos151.RamseySilentTrees

/-! The multigraphs of double labels. A multigraph on the marks is a
symmetric multiplicity without loops. The doubles of a labeling at six
blanks, twenty singletons and thirty-six incidences form a multigraph
whose degrees are the shortfalls of the six rows from six entries. The
multigraphs with degrees 2, 2, 3, 3, 3 and 3 are enumerated by choosing
the multiplicity of one pair of marks after another, and the enumeration
is complete: every multigraph with these degrees is in the list. -/
open Finset

namespace Erdos151

/-- A multigraph on the marks: symmetric, without loops. -/
structure Multi (ν : Fin 6 → Fin 6 → ℕ) : Prop where
  /-- The multiplicity does not depend on the order of the marks. -/
  symm : ∀ a b, ν a b = ν b a
  /-- No loop at a mark. -/
  loop : ∀ a, ν a a = 0

/-- Six numbers, one per mark. -/
abbrev Multi.Six := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- The number at one mark. -/
def Multi.get6 (d : Multi.Six) (a : Fin 6) : ℕ :=
  match a with
  | ⟨0, _⟩ => d.1
  | ⟨1, _⟩ => d.2.1
  | ⟨2, _⟩ => d.2.2.1
  | ⟨3, _⟩ => d.2.2.2.1
  | ⟨4, _⟩ => d.2.2.2.2.1
  | ⟨5, _⟩ => d.2.2.2.2.2

/-- Lower the number at one mark. -/
def Multi.sub6 (d : Multi.Six) (a : Fin 6) (m : ℕ) : Multi.Six :=
  match a with
  | ⟨0, _⟩ => ⟨d.1 - m, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2⟩
  | ⟨1, _⟩ => ⟨d.1, d.2.1 - m, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2⟩
  | ⟨2, _⟩ => ⟨d.1, d.2.1, d.2.2.1 - m, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2⟩
  | ⟨3, _⟩ => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1 - m, d.2.2.2.2.1, d.2.2.2.2.2⟩
  | ⟨4, _⟩ => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1 - m, d.2.2.2.2.2⟩
  | ⟨5, _⟩ => ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2 - m⟩

theorem Multi.get6_sub6 (d : Multi.Six) (a b c : Fin 6) (m n : ℕ) :
    Multi.get6 (Multi.sub6 (Multi.sub6 d a m) b n) c =
      Multi.get6 d c - (if c = a then m else 0) - (if c = b then n else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Multi.get6, Multi.sub6]

theorem Multi.get6_zero {d : Multi.Six} (h : ∀ a : Fin 6, Multi.get6 d a = 0) :
    d = (0, 0, 0, 0, 0, 0) := by
  obtain ⟨a, b, c, d, e, f⟩ := d
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [Multi.get6] at h0 h1 h2 h3 h4 h5
  simp only [h0, h1, h2, h3, h4, h5]

/-- The remaining degrees of the six marks and, for each mark, the
number of pairs of marks still to come. -/
abbrev Multi.St := Multi.Six × Multi.Six

/-- The remaining degree of one mark. -/
def Multi.get (s : Multi.St) (a : Fin 6) : ℕ := Multi.get6 s.1 a

/-- The number of pairs still to come at one mark. -/
def Multi.cnt (s : Multi.St) (a : Fin 6) : ℕ := Multi.get6 s.2 a

/-- Take one pair of marks: its multiplicity lowers the remaining degrees
of its two marks, and the pair lowers their numbers of pairs to come. -/
def Multi.consume (s : Multi.St) (a b : Fin 6) (m : ℕ) : Multi.St :=
  (Multi.sub6 (Multi.sub6 s.1 a m) b m, Multi.sub6 (Multi.sub6 s.2 a 1) b 1)

theorem Multi.get_consume (s : Multi.St) (a b c : Fin 6) (m : ℕ) :
    Multi.get (Multi.consume s a b m) c = Multi.get s c - (if c = a then m else 0) - (if c = b then m else 0) :=
  Multi.get6_sub6 s.1 a b c m m

theorem Multi.cnt_consume (s : Multi.St) (a b c : Fin 6) (m : ℕ) :
    Multi.cnt (Multi.consume s a b m) c = Multi.cnt s c - (if c = a then 1 else 0) - (if c = b then 1 else 0) :=
  Multi.get6_sub6 s.2 a b c 1 1

/-- No degrees remain. -/
def Multi.zero : Multi.St := ((0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0))

/-- The pairs of distinct marks, the smaller first. -/
def Multi.pairs : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun a => ((List.finRange 6).filter fun b => a < b).map fun b => (a, b)

/-- Set the multiplicity of one pair of marks, in both orders. -/
def Multi.set (ν : Fin 6 → Fin 6 → ℕ) (p : Fin 6 × Fin 6) (m : ℕ) : Fin 6 → Fin 6 → ℕ :=
  fun a b => if (a, b) = p ∨ (b, a) = p then m else ν a b

/-- Append the results of `f 0`, …, `f (k - 1)`. -/
def Multi.sumTo (f : ℕ → List (Fin 6 → Fin 6 → ℕ)) : ℕ → List (Fin 6 → Fin 6 → ℕ)
  | 0 => []
  | k + 1 => Multi.sumTo f k ++ f k

/-- The number of pairs of `ps` at a mark. -/
def Multi.rem (ps : List (Fin 6 × Fin 6)) (a : Fin 6) : ℕ :=
  (ps.filter fun q => q.1 = a ∨ q.2 = a).length

/-- The remaining degrees can still be met: a mark needs a pair for
every three of its remaining degrees. -/
def Multi.feasible (s : Multi.St) : Bool :=
  decide (∀ a : Fin 6, Multi.get s a ≤ 3 * Multi.cnt s a)

/-- The multigraphs on the pairs of `ps` that complete the partial
multigraph `w` to the remaining degrees and pairs `s`. The multiplicity
of the first pair runs from zero to the smaller remaining degree of its
two marks, and no degree may remain at the end. -/
def Multi.enum : List (Fin 6 × Fin 6) → Multi.St → (Fin 6 → Fin 6 → ℕ) →
    List (Fin 6 → Fin 6 → ℕ)
  | [], s, w => if s.1 = (0, 0, 0, 0, 0, 0) then [w] else []
  | p :: ps, s, w =>
      if Multi.feasible s then
        Multi.sumTo (fun m => Multi.enum ps (Multi.consume s p.1 p.2 m) (Multi.set w p m))
          (Nat.min (Multi.get s p.1) (Multi.get s p.2) + 1)
      else []

/-- The degrees of the doubles at six blanks, twenty singletons and
thirty-six incidences: the two rows with four private vertices fall
short by two, the others by three. Every mark has five pairs. -/
def Multi.six : Multi.St := ((2, 2, 3, 3, 3, 3), (5, 5, 5, 5, 5, 5))

/-- The multigraphs with these degrees. -/
def Multi.all : List (Fin 6 → Fin 6 → ℕ) := Multi.enum Multi.pairs Multi.six (fun _ _ => 0)

theorem Multi.get_six (a : Fin 6) : Multi.get Multi.six a = ![2, 2, 3, 3, 3, 3] a := by
  fin_cases a <;> rfl

theorem Multi.cnt_six (a : Fin 6) : Multi.cnt Multi.six a = Multi.rem Multi.pairs a := by
  fin_cases a <;> decide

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
@[reducible] def Config.plain (cfg : Config) : Prop :=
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

theorem Multi.set_set (ν : Fin 6 → Fin 6 → ℕ) (p : Fin 6 × Fin 6) (m : ℕ) :
    Multi.set (Multi.set ν p 0) p m = Multi.set ν p m := by
  funext a b
  unfold Multi.set
  by_cases c : (a, b) = p ∨ (b, a) = p
  · simp only [ite_eq_left c]
  · simp only [ite_eq_right c]

theorem Multi.mem_sumTo {f : ℕ → List (Fin 6 → Fin 6 → ℕ)} {m k : ℕ} (h : m < k) :
    f m ⊆ Multi.sumTo f k := by
  induction k with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ k ih =>
    rw [Multi.sumTo]
    intro x hx
    rw [List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · exact Or.inl (ih h' hx)
    · exact Or.inr (h' ▸ hx)

/-- One pair of marks contributes to the degree of each of its marks. -/
theorem Multi.sum_pair (p : Fin 6 × Fin 6) (m : ℕ) (a : Fin 6) (hp : p.1 ≠ p.2) :
    ∑ b, (if (a, b) = p ∨ (b, a) = p then m else 0) = if a = p.1 ∨ a = p.2 then m else 0 := by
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

/-- Every pair of `Multi.pairs` has two distinct marks. -/
theorem Multi.pairs_ne : ∀ p ∈ Multi.pairs, p.1 ≠ p.2 := by
  decide

/-- The pairs are listed once. -/
theorem Multi.pairs_nodup : Multi.pairs.Nodup := by
  decide

/-- No pair of `Multi.pairs` is listed in both orders. -/
theorem Multi.pairs_mirror : ∀ p ∈ Multi.pairs, (p.2, p.1) ∉ Multi.pairs := by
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

/-- The number of pairs at a mark grows by one for the first pair. -/
theorem Multi.rem_cons (p : Fin 6 × Fin 6) (ps : List (Fin 6 × Fin 6)) (a : Fin 6) :
    Multi.rem (p :: ps) a = Multi.rem ps a + if p.1 = a ∨ p.2 = a then 1 else 0 := by
  by_cases h : p.1 = a ∨ p.2 = a
  · simp [Multi.rem, h]
  · simp [Multi.rem, h]

/-- The degree of one mark over the pairs of a list. -/
def Multi.rest (ps : List (Fin 6 × Fin 6)) (ν : Fin 6 → Fin 6 → ℕ) (a : Fin 6) : ℕ :=
  ∑ b, if (a, b) ∈ ps ∨ (b, a) ∈ ps then ν a b else 0

theorem Multi.rest_cons {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) {p : Fin 6 × Fin 6} (hp : p.1 ≠ p.2)
    {ps : List (Fin 6 × Fin 6)} (hp1 : p ∉ ps) (hp2 : (p.2, p.1) ∉ ps) (a : Fin 6) :
    Multi.rest (p :: ps) ν a = Multi.rest ps ν a + if a = p.1 ∨ a = p.2 then ν p.1 p.2 else 0 := by
  have key (b) : (if (a, b) ∈ p :: ps ∨ (b, a) ∈ p :: ps then ν a b else 0) =
      (if (a, b) ∈ ps ∨ (b, a) ∈ ps then ν a b else 0) +
      (if (a, b) = p ∨ (b, a) = p then ν p.1 p.2 else 0) := by
    by_cases e1 : (a, b) = p
    · have nb : (b, a) ≠ p := fun e => hp ((Prod.mk.inj e1).1.symm.trans (Prod.mk.inj e).2)
      have m2 : (b, a) ∉ ps := fun m => hp2 (by rw [← e1]; exact m)
      have e : ν a b = ν p.1 p.2 := by rw [(Prod.mk.inj e1).1, (Prod.mk.inj e1).2]
      simp [List.mem_cons, e1, nb, m2, e, hp1]
    by_cases e2 : (b, a) = p
    · have m1 : (a, b) ∉ ps := fun m => hp2 (by
        rw [(Prod.mk.inj e2).2, (Prod.mk.inj e2).1] at m
        exact m)
      have e : ν a b = ν p.1 p.2 := by
        rw [(Prod.mk.inj e2).2, (Prod.mk.inj e2).1]
        exact h.symm _ _
      simp [List.mem_cons, e1, e2, m1, e, hp1]
    · simp [List.mem_cons, e1, e2]
  unfold Multi.rest
  rw [sum_congr rfl (fun b _ => key b), sum_add_distrib, Multi.sum_pair p _ a hp]

theorem Multi.rest_le {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν) (h3 : ∀ a b, ν a b ≤ 3) :
    ∀ (ps : List (Fin 6 × Fin 6)), ps.Nodup → (∀ q ∈ ps, q.1 ≠ q.2) →
      (∀ q ∈ ps, (q.2, q.1) ∉ ps) → ∀ a, Multi.rest ps ν a ≤ 3 * Multi.rem ps a := by
  intro ps
  induction ps with
  | nil => intro _ _ _ a; simp [Multi.rest, Multi.rem]
  | cons p ps ih =>
    intro hnd hne hmir a
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
    have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
    have m1 : p ∉ ps := h1
    have m2 : (p.2, p.1) ∉ ps :=
      fun m => hmir p (List.mem_cons_self ..) (List.mem_cons.mpr (Or.inr m))
    have hmir' : ∀ q ∈ ps, (q.2, q.1) ∉ ps :=
      fun q hq hm => hmir q (List.mem_cons_of_mem _ hq) (List.mem_cons.mpr (Or.inr hm))
    have ihl := ih h2 (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hmir' a
    rw [Multi.rest_cons h hp m1 m2 a, Multi.rem_cons]
    have hle : ν p.1 p.2 ≤ 3 := h3 p.1 p.2
    by_cases ha : a = p.1 ∨ a = p.2
    · rw [ite_eq_left ha, ite_eq_left (ha.imp Eq.symm Eq.symm)]
      omega
    · rw [ite_eq_right ha, ite_eq_right (fun hc => ha (hc.imp Eq.symm Eq.symm))]
      omega

/-- The enumeration is complete: every multigraph with entries at most
three whose degrees over the pairs of `ps` are the remaining degrees `s`
is completed by one of the partial multigraphs of the list. -/
theorem Multi.mem_enum (ν : Fin 6 → Fin 6 → ℕ) (h : Multi ν) (h3 : ∀ a b, ν a b ≤ 3) :
    ∀ (ps : List (Fin 6 × Fin 6)) (s : Multi.St) (w : Fin 6 → Fin 6 → ℕ),
      (∀ a, Multi.get s a = Multi.rest ps ν a) → (∀ a, Multi.cnt s a = Multi.rem ps a) →
      (∀ a b, (a, b) ∉ ps → (b, a) ∉ ps → w a b = ν a b) →
      ps.Nodup → (∀ q ∈ ps, q.1 ≠ q.2) → (∀ q ∈ ps, (q.2, q.1) ∉ ps) →
      ν ∈ Multi.enum ps s w := by
  intro ps
  induction ps with
  | nil =>
    intro s w hs hc hw _ _ _
    have hz : s.1 = (0, 0, 0, 0, 0, 0) := Multi.get6_zero (fun a => by
      show Multi.get s a = 0
      rw [hs a]
      simp [Multi.rest])
    have e : w = ν := funext fun a => funext fun b =>
      hw a b (fun hc => absurd hc List.not_mem_nil) (fun hc => absurd hc List.not_mem_nil)
    rw [e]
    show ν ∈ (if s.1 = (0, 0, 0, 0, 0, 0) then [ν] else [])
    rw [ite_eq_left hz]
    exact List.mem_singleton.mpr rfl
  | cons p ps ih =>
    intro s w hs hc hw hnd hne hmir
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hnd
    have hp : p.1 ≠ p.2 := hne p (List.mem_cons_self ..)
    have hmir' : ∀ q ∈ ps, (q.2, q.1) ∉ ps :=
      fun q hq hm => hmir q (List.mem_cons_of_mem _ hq) (List.mem_cons.mpr (Or.inr hm))
    have hne' : ∀ q ∈ ps, q.1 ≠ q.2 := fun q hq => hne q (List.mem_cons_of_mem _ hq)
    have hfeas : Multi.feasible s = true :=
      decide_eq_true (fun a => by rw [hs a, hc a]; exact Multi.rest_le h h3 _ hnd hne hmir a)
    have m1 : p ∉ ps := h1
    have m2 : (p.2, p.1) ∉ ps :=
      fun m => hmir p (List.mem_cons_self ..) (List.mem_cons.mpr (Or.inr m))
    have rest1 : Multi.rest (p :: ps) ν p.1 = Multi.rest ps ν p.1 + ν p.1 p.2 := by
      rw [Multi.rest_cons h hp m1 m2, ite_eq_left (Or.inl rfl)]
    have rest2 : Multi.rest (p :: ps) ν p.2 = Multi.rest ps ν p.2 + ν p.1 p.2 := by
      rw [Multi.rest_cons h hp m1 m2, ite_eq_left (Or.inr rfl)]
    have hlt : ν p.1 p.2 < Nat.min (Multi.get s p.1) (Multi.get s p.2) + 1 :=
      Nat.lt_succ_of_le (Nat.le_min.mpr
        ⟨by rw [hs p.1, rest1]; omega, by rw [hs p.2, rest2]; omega⟩)
    have hmem : ν ∈ Multi.enum ps (Multi.consume s p.1 p.2 (ν p.1 p.2)) (Multi.set w p (ν p.1 p.2)) :=
      ih _ _ (fun a => by
        rw [Multi.get_consume]
        have e := hs a
        rw [Multi.rest_cons h hp m1 m2 a] at e
        by_cases h1 : a = p.1
        · subst h1
          rw [ite_eq_left (Or.inl rfl)] at e
          rw [ite_eq_left rfl, ite_eq_right hp]
          omega
        · by_cases h2 : a = p.2
          · subst h2
            rw [ite_eq_left (Or.inr rfl)] at e
            rw [ite_eq_left rfl, ite_eq_right (Ne.symm hp)]
            omega
          · rw [ite_eq_right (Or.rec h1 h2)] at e
            rw [ite_eq_right h1, ite_eq_right h2]
            exact e)
        (fun a => by
          rw [Multi.cnt_consume]
          have e := hc a
          rw [Multi.rem_cons] at e
          by_cases h1 : a = p.1
          · subst h1
            rw [ite_eq_left (Or.inl rfl)] at e
            rw [ite_eq_left rfl, ite_eq_right hp]
            omega
          · by_cases h2 : a = p.2
            · subst h2
              rw [ite_eq_left (Or.inr rfl)] at e
              rw [ite_eq_left rfl, ite_eq_right (Ne.symm hp)]
              omega
            · rw [ite_eq_right (Or.rec (Ne.symm h1) (Ne.symm h2))] at e
              rw [ite_eq_right h1, ite_eq_right h2]
              exact e)
        (fun a b hab1 hab2 => by
          unfold Multi.set
          by_cases c : (a, b) = p ∨ (b, a) = p
          · rw [ite_eq_left c]
            rcases c with e | e
            · rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
            · rw [h.symm, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
          · rw [ite_eq_right c]
            exact hw a b (fun m => by
              rcases List.mem_cons.mp m with e | e
              · exact c (Or.inl e)
              · exact hab1 e) (fun m => by
              rcases List.mem_cons.mp m with e | e
              · exact c (Or.inr e)
              · exact hab2 e))
        h2 hne' hmir'
    rw [Multi.enum, ite_eq_left hfeas]
    exact Multi.mem_sumTo hlt hmem

/-- Every multigraph with the degrees of the doubles is in `Multi.all`. -/
theorem Multi.mem_all {ν : Fin 6 → Fin 6 → ℕ} (h : Multi ν)
    (hd : ∀ a, ∑ b, ν a b = ![2, 2, 3, 3, 3, 3] a) : ν ∈ Multi.all := by
  have h3 : ∀ a b, ν a b ≤ 3 := by
    intro a b
    have top : (![2, 2, 3, 3, 3, 3] a : ℕ) ≤ 3 := by fin_cases a <;> decide
    have := single_le_sum (f := fun c => ν a c) (fun c _ => Nat.zero_le _) (mem_univ b)
    rw [hd a] at this
    exact this.trans top
  refine Multi.mem_enum ν h h3 Multi.pairs Multi.six (fun _ _ => 0) ?_ ?_ ?_ Multi.pairs_nodup
    Multi.pairs_ne Multi.pairs_mirror
  · intro a
    have e : Multi.rest Multi.pairs ν a = ∑ b, ν a b := by
      unfold Multi.rest
      apply sum_congr rfl
      intro b _
      by_cases c : (a, b) ∈ Multi.pairs ∨ (b, a) ∈ Multi.pairs
      · rw [ite_eq_left c]
      · rw [ite_eq_right c]
        exact (Multi.vanish_pairs h a b (fun m => c (Or.inl m)) (fun m => c (Or.inr m))).symm
    rw [Multi.get_six, e, hd a]
  · intro a
    exact Multi.cnt_six a
  · intro a b h1 h2
    exact (Multi.vanish_pairs h a b h1 h2).symm

/-- A member of a `sumTo` list comes from one multiplicity below the bound. -/
theorem Multi.mem_sumTo_iff {f : ℕ → List (Fin 6 → Fin 6 → ℕ)} {k : ℕ} {χ : Fin 6 → Fin 6 → ℕ} :
    χ ∈ Multi.sumTo f k ↔ ∃ m, m < k ∧ χ ∈ f m := by
  induction k with
  | zero => simp [Multi.sumTo]
  | succ k ih =>
    rw [Multi.sumTo, List.mem_append, ih]
    constructor
    · rintro (⟨m, hm, h⟩ | h)
      · exact ⟨m, Nat.lt_succ_of_lt hm, h⟩
      · exact ⟨k, Nat.lt_succ_self k, h⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm'
      · exact Or.inl ⟨m, hm', h⟩
      · exact Or.inr (hm' ▸ h)

/-- The five pairs of the mark 0 come first. -/
theorem Multi.pairs_eq5 :
    Multi.pairs = (0, 1) :: (0, 2) :: (0, 3) :: (0, 4) :: (0, 5) :: Multi.pairs.drop 5 := by
  decide

/-- Apply multiplicities to the first pairs of a list. -/
def Multi.apply : List ℕ → List (Fin 6 × Fin 6) → Multi.St → (Fin 6 → Fin 6 → ℕ) →
    Multi.St × (Fin 6 → Fin 6 → ℕ)
  | [], _, s, w => (s, w)
  | _ :: _, [], s, w => (s, w)
  | m :: ms, p :: ps, s, w =>
      Multi.apply ms ps (Multi.consume s p.1 p.2 m) (Multi.set w p m)

/-- The multigraphs completing a choice of multiplicities for the first
pairs, each below the bound of its pair. -/
def Multi.piece (ms : List ℕ) : List (Fin 6 → Fin 6 → ℕ) :=
  match Multi.apply ms Multi.pairs Multi.six (fun _ _ => 0) with
  | (s, w) => Multi.enum (Multi.pairs.drop ms.length) s w

/-- A renaming fit for the marks of the groups of four: it exchanges the
marks 0 and 1, or fixes both, and is a permutation. -/
@[reducible] def Multi.Good (f : Fin 6 → Fin 6) : Prop :=
  (f 0 = 0 ∧ f 1 = 1 ∨ f 0 = 1 ∧ f 1 = 0) ∧ Function.Bijective f

end Erdos151
