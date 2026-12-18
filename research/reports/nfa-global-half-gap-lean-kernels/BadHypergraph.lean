import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace BadHypergraph

variable {Vertex : Type*} [DecidableEq Vertex]

/-- The set of all `t`-subsets of `pool` that contain at least one bad edge. -/
def contaminated (pool : Finset Vertex) (bad : Finset (Finset Vertex))
    (t : ℕ) : Finset (Finset Vertex) :=
  bad.biUnion (fun e => (pool.powersetCard t).filter (e ⊆ ·))

@[simp] theorem mem_contaminated (pool : Finset Vertex)
    (bad : Finset (Finset Vertex)) (t : ℕ) (s : Finset Vertex) :
    s ∈ contaminated pool bad t ↔
      s ∈ pool.powersetCard t ∧ ∃ e ∈ bad, e ⊆ s := by
  unfold contaminated
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨e, he, hs, hes⟩
    exact ⟨hs, e, he, hes⟩
  · rintro ⟨hs, e, he, hes⟩
    exact ⟨e, he, hs, hes⟩

/-- The ordinary finite union bound, with exact extension counts for
a fixed bad `d`-set. -/
theorem card_contaminated_le (pool : Finset Vertex) (bad : Finset (Finset Vertex))
    (d t : ℕ) (hdt : d ≤ t) (hbad : ∀ e ∈ bad, e ⊆ pool ∧ e.card = d) :
    (contaminated pool bad t).card ≤
      bad.card * (pool.card - d).choose (t - d) := by
  unfold contaminated
  refine Finset.card_biUnion_le.trans ?_
  apply le_of_eq
  apply Finset.sum_const_nat
  intro e he
  obtain ⟨hsub, hcard⟩ := hbad e he
  rw [Finset.card_filter_powersetCard_subset e pool t hsub (hcard ▸ hdt), hcard]

/-- Exact unnormalized expectation: count incidence between a candidate
subset and one of the bad edges that it contains. -/
theorem sum_incidence (pool : Finset Vertex) (bad : Finset (Finset Vertex))
    (d t : ℕ) (hdt : d ≤ t) (hbad : ∀ e ∈ bad, e ⊆ pool ∧ e.card = d) :
    ∑ s ∈ pool.powersetCard t, (bad.filter (fun e => e ⊆ s)).card =
      bad.card * (pool.card - d).choose (t - d) := by
  calc
    _ = ∑ s ∈ pool.powersetCard t, ∑ e ∈ bad, if e ⊆ s then (1 : ℕ) else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ bad, ∑ s ∈ pool.powersetCard t, if e ⊆ s then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ e ∈ bad, ((pool.powersetCard t).filter (e ⊆ ·)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = _ := by
      apply Finset.sum_const_nat
      intro e he
      obtain ⟨hsub, hcard⟩ := hbad e he
      rw [Finset.card_filter_powersetCard_subset e pool t hsub (hcard ▸ hdt), hcard]

/-- Clearing the denominator of the uniform subset calculation uses
a binomial incidence identity and the positivity of the number of trials. -/
theorem extension_count_lt (M d t B : ℕ) (hdt : d ≤ t) (htM : t ≤ M)
    (h : B * t.choose d < M.choose d) :
    B * (M - d).choose (t - d) < M.choose t := by
  have hm : B * t.choose d * M.choose t < M.choose d * M.choose t :=
    Nat.mul_lt_mul_of_pos_right h (Nat.choose_pos htM)
  apply Nat.lt_of_mul_lt_mul_left (a := M.choose d)
  calc
    M.choose d * (B * (M - d).choose (t - d)) =
        B * (M.choose d * (M - d).choose (t - d)) := by ac_rfl
    _ = B * (M.choose t * t.choose d) := by rw [Nat.choose_mul hdt]
    _ = B * t.choose d * M.choose t := by ac_rfl
    _ < M.choose d * M.choose t := hm

/-- Exact uniform-hypergraph avoidance: fewer than one bad edge on average
implies an avoiding subset of the prescribed cardinality. -/
theorem exists_avoiding (pool : Finset Vertex) (bad : Finset (Finset Vertex))
    (d t : ℕ) (hdt : d ≤ t) (ht : t ≤ pool.card)
    (hbad : ∀ e ∈ bad, e ⊆ pool ∧ e.card = d)
    (havg : bad.card * t.choose d < pool.card.choose d) :
    ∃ s : Finset Vertex, s ⊆ pool ∧ s.card = t ∧ ∀ e ∈ bad, ¬e ⊆ s := by
  have hlt : (contaminated pool bad t).card < (pool.powersetCard t).card := by
    rw [Finset.card_powersetCard]
    exact (card_contaminated_le pool bad d t hdt hbad).trans_lt
      (extension_count_lt pool.card d t bad.card hdt ht havg)
  obtain ⟨s, hs, hsbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  refine ⟨s, hsub, hcard, ?_⟩
  intro e he hes
  exact hsbad ((mem_contaminated pool bad t s).mpr ⟨hs, e, he, hes⟩)

/-- Convenience specialization to the complete finite universe. -/
theorem exists_avoiding_univ [Fintype Vertex] (bad : Finset (Finset Vertex))
    (d t : ℕ) (hdt : d ≤ t) (ht : t ≤ Fintype.card Vertex)
    (hbad : ∀ e ∈ bad, e.card = d)
    (havg : bad.card * t.choose d < (Fintype.card Vertex).choose d) :
    ∃ s : Finset Vertex, s.card = t ∧ ∀ e ∈ bad, ¬e ⊆ s := by
  obtain ⟨s, _, hcard, havoid⟩ :=
    exists_avoiding (Finset.univ : Finset Vertex) bad d t hdt
      (by simpa using ht) (fun e he => ⟨Finset.subset_univ e, hbad e he⟩)
      (by simpa using havg)
  exact ⟨s, hcard, havoid⟩

theorem exists_avoiding_fin (M d t : ℕ) (bad : Finset (Finset (Fin M)))
    (hdt : d ≤ t) (ht : t ≤ M) (hbad : ∀ e ∈ bad, e.card = d)
    (havg : bad.card * t.choose d < M.choose d) :
    ∃ s : Finset (Fin M), s.card = t ∧ ∀ e ∈ bad, ¬e ⊆ s := by
  exact exists_avoiding_univ bad d t hdt (by simpa using ht) hbad (by simpa using havg)

#print axioms card_contaminated_le
#print axioms sum_incidence
#print axioms extension_count_lt
#print axioms exists_avoiding
#print axioms exists_avoiding_univ
#print axioms exists_avoiding_fin

end BadHypergraph
