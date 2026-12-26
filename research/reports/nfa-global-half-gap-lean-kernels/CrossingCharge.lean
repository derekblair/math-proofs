import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

namespace CrossingCharge

variable {Run Window : Type*} [DecidableEq Window]

/-- A bad edge is a set of exactly `d` windows, all crossed by one
accepted run. Repeated witnesses contribute only once to the family. -/
def badSets (runs : Finset Run) (crossed : Run → Finset Window) (d : ℕ) :
    Finset (Finset Window) :=
  runs.biUnion fun r => (crossed r).powersetCard d

@[simp] theorem mem_badSets (runs : Finset Run) (crossed : Run → Finset Window)
    (d : ℕ) (e : Finset Window) :
    e ∈ badSets runs crossed d ↔ e.card = d ∧ ∃ r ∈ runs, e ⊆ crossed r := by
  simp only [badSets, Finset.mem_biUnion, Finset.mem_powersetCard]
  constructor
  · rintro ⟨r, hr, he, hd⟩
    exact ⟨hd, r, hr, he⟩
  · rintro ⟨hd, r, hr, he⟩
    exact ⟨r, hr, he, hd⟩

/-- Retaining each run's actual crossing count gives a finer bound. -/
theorem card_badSets_le_sum (runs : Finset Run) (crossed : Run → Finset Window)
    (d : ℕ) :
    (badSets runs crossed d).card ≤ ∑ r ∈ runs, (crossed r).card.choose d := by
  unfold badSets
  simpa only [Finset.card_powersetCard] using
    (Finset.card_biUnion_le (s := runs) (t := fun r => (crossed r).powersetCard d))

/-- Charging each bad edge to each witness can only overcount. -/
theorem card_badSets_le (runs : Finset Run) (crossed : Run → Finset Window)
    (d s : ℕ) (hcross : ∀ r ∈ runs, (crossed r).card ≤ s) :
    (badSets runs crossed d).card ≤ runs.card * s.choose d := by
  refine Finset.card_biUnion_le_card_mul _ _ _ fun r hr => ?_
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_choose d (hcross r hr)

/-- The exact threshold for the next hypergraph-avoidance step can be
tested using only the number of accepted runs and the per-run budget. -/
theorem badSets_below_threshold (runs : Finset Run)
    (crossed : Run → Finset Window) (pool : Finset Window) (d s t : ℕ)
    (hcross : ∀ r ∈ runs, (crossed r).card ≤ s)
    (hcount : runs.card * s.choose d * t.choose d < pool.card.choose d) :
    (badSets runs crossed d).card * t.choose d < pool.card.choose d :=
  (Nat.mul_le_mul_right _ (card_badSets_le runs crossed d s hcross)).trans_lt hcount

/-- A factorial-cleared power threshold is convenient when the pool
size is linear in the original word length. -/
theorem badSets_below_power_threshold (runs : Finset Run)
    (crossed : Run → Finset Window) (pool : Finset Window) (d s t : ℕ)
    (hcross : ∀ r ∈ runs, (crossed r).card ≤ s)
    (hcount : runs.card * (s.choose d * t.choose d * d.factorial) <
      (pool.card + 1 - d)^d) :
    (badSets runs crossed d).card * t.choose d < pool.card.choose d := by
  apply badSets_below_threshold runs crossed pool d s t hcross
  apply Nat.lt_of_mul_lt_mul_left (a := d.factorial)
  calc
    d.factorial * (runs.card * s.choose d * t.choose d) =
      runs.card * (s.choose d * t.choose d * d.factorial) := by ac_rfl
    _ < (pool.card + 1 - d)^d := hcount
    _ ≤ pool.card.descFactorial d := pool.card.pow_sub_le_descFactorial d
    _ = d.factorial * pool.card.choose d :=
      Nat.descFactorial_eq_factorial_mul_choose _ _

/-- In particular, a selected family avoids every bad edge exactly when
no single accepted run crosses at least `d` of its windows. -/
theorem avoids_badSets_iff (runs : Finset Run) (crossed : Run → Finset Window)
    (d : ℕ) (selected : Finset Window) :
    (∀ e ∈ badSets runs crossed d, ¬e ⊆ selected) ↔
      ∀ r ∈ runs, (selected ∩ crossed r).card < d := by
  constructor
  · intro hav r hr
    apply Nat.lt_of_not_ge
    intro hc
    obtain ⟨e, he, hd⟩ := Finset.exists_subset_card_eq hc
    exact hav e ((mem_badSets runs crossed d e).2
      ⟨hd, r, hr, he.trans Finset.inter_subset_right⟩)
      (he.trans Finset.inter_subset_left)
  · intro h e he hs
    obtain ⟨hd, r, hr, hcross⟩ := (mem_badSets runs crossed d e).1 he
    have hle : d ≤ (selected ∩ crossed r).card := by
      rw [← hd]
      exact Finset.card_le_card (Finset.subset_inter hs hcross)
    exact (Nat.not_lt_of_ge hle) (h r hr)

/-- Data conversion for avoidance over a restricted pool. -/
theorem badSets_subset_pool (runs : Finset Run) (crossed : Run → Finset Window)
    (pool : Finset Window) (d : ℕ) (hpool : ∀ r ∈ runs, crossed r ⊆ pool) :
    ∀ e ∈ badSets runs crossed d, e ⊆ pool ∧ e.card = d := by
  intro e he
  obtain ⟨hd, r, hr, hcross⟩ := (mem_badSets runs crossed d e).1 he
  exact ⟨hcross.trans (hpool r hr), hd⟩

#print axioms mem_badSets
#print axioms card_badSets_le_sum
#print axioms card_badSets_le
#print axioms badSets_below_threshold
#print axioms badSets_below_power_threshold
#print axioms avoids_badSets_iff
#print axioms badSets_subset_pool
end CrossingCharge
