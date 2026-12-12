import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Elementary ordered finite Ramsey for pair colors. No symmetry is required:
only the value of the color on positions in increasing order is used. -/
namespace RamseyPairs

variable {Vertex Color : Type*} [LinearOrder Vertex] [Fintype Color]

/-- A convenient (nonoptimal) explicit Ramsey threshold. -/
def bound (q k : ℕ) : ℕ :=
  (q + 1) ^ (q * (k - 1) + 1)

section NonemptyColor

variable [Nonempty Color]

/-- From a sufficiently large pool, greedily retain a sequence for which
every vertex has a fixed color toward all later vertices. -/
theorem exists_forward (color : Vertex → Vertex → Color) (m : ℕ)
    (pool : Finset Vertex) (hpool : (Fintype.card Color + 1) ^ m ≤ pool.card) :
    ∃ (s : Finset Vertex) (tag : Vertex → Color), s ⊆ pool ∧ s.card = m ∧
      ∀ x ∈ s, ∀ y ∈ s, x < y → color x y = tag x := by
  classical
  induction m generalizing pool with
  | zero =>
      exact ⟨∅, fun _ => Classical.choice inferInstance, by simp⟩
  | succ m ih =>
      let q := Fintype.card Color
      let b := (q + 1) ^ m
      have hb : 0 < b := Nat.pow_pos (Nat.succ_pos q)
      have hpool' : b * (q + 1) ≤ pool.card := by
        simpa only [pow_succ] using hpool
      have hne : pool.Nonempty := Finset.card_pos.mp
        (lt_of_lt_of_le (Nat.mul_pos hb (Nat.succ_pos q)) hpool')
      let a := pool.min' hne
      have ha : a ∈ pool := Finset.min'_mem pool hne
      have he : q * b ≤ (pool.erase a).card := by
        rw [Finset.card_erase_of_mem ha]
        rw [Nat.mul_add, Nat.mul_one] at hpool'
        rw [Nat.mul_comm b q] at hpool'
        omega
      obtain ⟨c, _, hc⟩ :=
        Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
          (s := pool.erase a) (t := (Finset.univ : Finset Color))
          (f := color a) (n := b) (by simp) Finset.univ_nonempty
          (by simpa [q] using he)
      let fiber := (pool.erase a).filter (fun v => color a v = c)
      obtain ⟨s, tag, hs, hcard, hforward⟩ := ih fiber hc
      have hslater : ∀ z ∈ s, a < z := by
        intro z hz
        have hmem : z ∈ pool.erase a := (Finset.mem_filter.mp (hs hz)).1
        have hmem' := Finset.mem_erase.mp hmem
        exact lt_of_le_of_ne (Finset.min'_le pool z hmem'.2) hmem'.1.symm
      have has : a ∉ s := fun h => (lt_irrefl a) (hslater a h)
      refine ⟨insert a s, fun v => if v = a then c else tag v, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ha
        · exact (Finset.mem_erase.mp ((Finset.mem_filter.mp (hs hz)).1)).2
      · rw [Finset.card_insert_of_notMem has, hcard]
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (lt_irrefl a hxy).elim
          · simpa using (Finset.mem_filter.mp (hs hy)).2
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (not_lt_of_ge (le_of_lt (hslater x hx)) hxy).elim
          · simpa [(hslater x hx).ne'] using hforward x hx y hy hxy

/-- Ordered multicolor Ramsey on a finite subset of any linear order.
The output has the exact requested cardinality. -/
theorem exists_homogeneous (color : Vertex → Vertex → Color) (k : ℕ)
    (pool : Finset Vertex) (hpool : bound (Fintype.card Color) k ≤ pool.card) :
    ∃ (s : Finset Vertex) (c : Color), s ⊆ pool ∧ s.card = k ∧
      ∀ x ∈ s, ∀ y ∈ s, x < y → color x y = c := by
  classical
  by_cases hz : k = 0
  · subst k
    exact ⟨∅, Classical.choice inferInstance, by simp⟩
  obtain ⟨greedy, tag, hsub, hcard, hgreedy⟩ := exists_forward color _ pool hpool
  have hmul : Fintype.card Color * (k - 1) < greedy.card := by omega
  obtain ⟨c, _, hc⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := greedy) (t := (Finset.univ : Finset Color))
      (f := tag) (n := k - 1) (by simp) (by simpa using hmul)
  have hc' : k ≤ (greedy.filter (fun a => tag a = c)).card := by omega
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq hc'
  refine ⟨s, c, hs.trans (Finset.filter_subset _ _) |>.trans hsub, hsc, ?_⟩
  intro x hx y hy hxy
  have hx' := Finset.mem_filter.mp (hs hx)
  have hy' := Finset.mem_filter.mp (hs hy)
  exact (hgreedy x hx'.1 y hy'.1 hxy).trans hx'.2

/-- Sorted cutoff form: the Ramsey witness is a strictly ordered embedding
of the requested finite ordinal into the cutoff pool. -/
theorem exists_ordered_embedding (color : Vertex → Vertex → Color) (k : ℕ)
    (pool : Finset Vertex) (hpool : bound (Fintype.card Color) k ≤ pool.card) :
    ∃ (cut : Fin k ↪o Vertex) (c : Color),
      (∀ i, cut i ∈ pool) ∧ ∀ i j : Fin k, i < j → color (cut i) (cut j) = c := by
  obtain ⟨s, c, hsub, hcard, hmono⟩ := exists_homogeneous color k pool hpool
  let cut := s.orderEmbOfFin hcard
  refine ⟨cut, c, fun i => hsub (s.orderEmbOfFin_mem hcard i), ?_⟩
  intro i j hij
  exact hmono (cut i) (s.orderEmbOfFin_mem hcard i)
    (cut j) (s.orderEmbOfFin_mem hcard j) (cut.strictMono hij)

end NonemptyColor

/-- The finite-color version without a nonempty-color assumption. The bound
already supplies a vertex, whose diagonal color witnesses nonemptiness. -/
theorem exists_ordered_embedding_anyFinite (color : Vertex → Vertex → Color) (k : ℕ)
    (pool : Finset Vertex) (hpool : bound (Fintype.card Color) k ≤ pool.card) :
    ∃ (cut : Fin k ↪o Vertex) (c : Color),
      (∀ i, cut i ∈ pool) ∧ ∀ i j : Fin k, i < j → color (cut i) (cut j) = c := by
  have hpos : 0 < bound (Fintype.card Color) k :=
    Nat.pow_pos (Nat.succ_pos _)
  obtain ⟨a, _⟩ := Finset.card_pos.mp (hpos.trans_le hpool)
  let : Nonempty Color := ⟨color a a⟩
  exact exists_ordered_embedding color k pool hpool

/-- Four increasing cut positions with one idempotent interval color.
The cocycle hypothesis is exactly the concatenation law for interval tags. -/
theorem exists_four_idempotent_cuts [Mul Color] (color : Vertex → Vertex → Color)
    (cocycle : ∀ (a b c : Vertex), a < b → b < c →
      color a c = color a b * color b c)
    (pool : Finset Vertex) (hpool : bound (Fintype.card Color) 4 ≤ pool.card) :
    ∃ (cut : Fin 4 ↪o Vertex) (e : Color),
      (∀ i, cut i ∈ pool) ∧
      (∀ i j : Fin 4, i < j → color (cut i) (cut j) = e) ∧ e * e = e := by
  obtain ⟨cut, e, hcut, hcolor⟩ := exists_ordered_embedding_anyFinite color 4 pool hpool
  refine ⟨cut, e, hcut, hcolor, ?_⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  calc
    e * e = color (cut 0) (cut 1) * color (cut 1) (cut 2) := by
      rw [hcolor 0 1 h01, hcolor 1 2 h12]
    _ = color (cut 0) (cut 2) :=
      (cocycle _ _ _ (cut.strictMono h01) (cut.strictMono h12)).symm
    _ = e := hcolor 0 2 (lt_trans h01 h12)

#print axioms exists_forward
#print axioms exists_homogeneous
#print axioms exists_ordered_embedding
#print axioms exists_ordered_embedding_anyFinite
#print axioms exists_four_idempotent_cuts

end RamseyPairs
