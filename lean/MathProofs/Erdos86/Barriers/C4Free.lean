import MathProofs.Erdos86.Barriers.Cube
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation

/-!
# Square-free cube subgraphs are exactly the `C₄`-free ones

The barrier statements use `SquareFree E`: no coordinate square of `Q_n` has all four edges in
`E`. The notes say "square-free" and "`C₄`-free" interchangeably. This module proves that the two
agree: for `E ⊆ cubeEdges n`, `SquareFree E` holds iff the simple graph `toGraph E` on the vertex
set of `Q_n` contains no copy of the 4-cycle `cycleGraph 4` (Mathlib's `SimpleGraph.Free`). It
also checks that `toGraph (cubeEdges n)` is the hypercube: two vertices are adjacent iff they
differ in exactly one coordinate.
-/

namespace MathProofs.Erdos86.Barriers

open Finset SimpleGraph

variable {n : ℕ}

/-- The spanning subgraph of `Q_n` with edge set `E` (an edge `(i, x)` joins `x` and
`insert i x`), as a simple graph on the vertices `Finset (Fin n)`. -/
def toGraph (E : Finset (Fin n × Finset (Fin n))) : SimpleGraph (Finset (Fin n)) :=
  SimpleGraph.fromRel (fun u v => ∃ e ∈ E, u = e.2 ∧ v = insert e.1 e.2)

/-- Flip coordinate `c` of the vertex `u`. -/
def flipCoord (c : Fin n) (u : Finset (Fin n)) : Finset (Fin n) :=
  if c ∈ u then u.erase c else insert c u

theorem mem_flip {a c : Fin n} {u : Finset (Fin n)} : a ∈ flipCoord c u ↔ (a ∈ u ↔ a ≠ c) := by
  unfold flipCoord
  split_ifs with h
  · rw [mem_erase]
    by_cases hac : a = c
    · subst hac
      simp [h]
    · simp [hac]
  · rw [mem_insert]
    by_cases hac : a = c
    · subst hac
      simp [h]
    · simp [hac]

theorem mem_flip_self (c : Fin n) (u : Finset (Fin n)) : c ∈ flipCoord c u ↔ c ∉ u := by
  rw [mem_flip]
  simp

theorem mem_flip_of_ne {a c : Fin n} (h : a ≠ c) (u : Finset (Fin n)) : a ∈ flipCoord c u ↔ a ∈ u := by
  rw [mem_flip]
  simp [h]

theorem flip_flip (c : Fin n) (u : Finset (Fin n)) : flipCoord c (flipCoord c u) = u := by
  ext a
  rw [mem_flip, mem_flip]
  tauto

theorem flip_ne (c : Fin n) (u : Finset (Fin n)) : flipCoord c u ≠ u := by
  intro h
  have := congrArg (c ∈ ·) h
  simp only [mem_flip, ne_eq, not_true_eq_false, iff_false, eq_iff_iff] at this
  tauto

theorem erase_flip_self (c : Fin n) (u : Finset (Fin n)) : (flipCoord c u).erase c = u.erase c := by
  ext a
  rw [mem_erase, mem_erase, mem_flip]
  tauto

theorem erase_flip_of_ne {c d : Fin n} (h : c ≠ d) (u : Finset (Fin n)) :
    (flipCoord d u).erase c = flipCoord d (u.erase c) := by
  ext a
  rw [mem_erase, mem_flip, mem_flip, mem_erase]
  by_cases hac : a = c
  · subst hac
    simp [h]
  · tauto

/-- Four coordinate flips returning to the start, with no immediate backtracking, traverse a
coordinate square. -/
theorem four_flips {i j k l : Fin n} {v : Finset (Fin n)} (hij : i ≠ j) (hjk : j ≠ k)
    (h : flipCoord l (flipCoord k (flipCoord j (flipCoord i v))) = v) : k = i ∧ l = j := by
  by_cases hki : k = i
  · rw [hki] at h
    refine ⟨hki, ?_⟩
    by_contra hlj
    have hj := congrArg (j ∈ ·) h
    simp only [eq_iff_iff] at hj
    rw [mem_flip_of_ne (Ne.symm hlj), mem_flip_of_ne (Ne.symm hij), mem_flip_self,
      mem_flip_of_ne (Ne.symm hij)] at hj
    tauto
  · exfalso
    by_cases hlk : l = k
    · rw [hlk] at h
      have hi := congrArg (i ∈ ·) h
      simp only [eq_iff_iff] at hi
      rw [mem_flip_of_ne (Ne.symm hki), mem_flip_of_ne (Ne.symm hki), mem_flip_of_ne hij,
        mem_flip_self] at hi
      tauto
    · have hk := congrArg (k ∈ ·) h
      simp only [eq_iff_iff] at hk
      rw [mem_flip_of_ne (Ne.symm hlk), mem_flip_self, mem_flip_of_ne (Ne.symm hjk),
        mem_flip_of_ne hki] at hk
      tauto

/-- Two edges of a direction at `y` and at `y` with coordinate `j` flipped are the two
`j`-translates of a common lower endpoint. -/
theorem pair_of_flip (P : Finset (Fin n) → Prop) (j : Fin n) (y : Finset (Fin n))
    (h1 : P y) (h2 : P (flipCoord j y)) : P (y.erase j) ∧ P (insert j (y.erase j)) := by
  by_cases hj : j ∈ y
  · have hf : flipCoord j y = y.erase j := by simp [flipCoord, hj]
    rw [hf] at h2
    exact ⟨h2, by rw [insert_erase hj]; exact h1⟩
  · have hf : flipCoord j y = insert j y := by simp [flipCoord, hj]
    rw [hf] at h2
    rw [erase_eq_of_notMem hj]
    exact ⟨h1, h2⟩

theorem toGraph_adj_of_mem {E : Finset (Fin n × Finset (Fin n))} {i : Fin n}
    {x : Finset (Fin n)} (hx : i ∉ x) (h : (i, x) ∈ E) : (toGraph E).Adj x (insert i x) := by
  rw [toGraph, fromRel_adj]
  refine ⟨fun h' => hx (h' ▸ mem_insert_self i x), Or.inl ⟨(i, x), h, rfl, rfl⟩⟩

/-- An edge of `toGraph E` flips one coordinate and comes from an edge of `E`. -/
theorem exists_of_toGraph_adj {E : Finset (Fin n × Finset (Fin n))} (hE : E ⊆ cubeEdges n)
    {u v : Finset (Fin n)} (h : (toGraph E).Adj u v) : ∃ i, v = flipCoord i u ∧ (i, u.erase i) ∈ E := by
  rw [toGraph, fromRel_adj] at h
  rcases h.2 with ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
  · have h1 : e.1 ∉ e.2 := mem_cubeEdges.1 (hE he)
    refine ⟨e.1, by simp [flipCoord, h1], ?_⟩
    rw [erase_eq_of_notMem h1]
    exact he
  · have h1 : e.1 ∉ e.2 := mem_cubeEdges.1 (hE he)
    refine ⟨e.1, by simp [flipCoord, erase_insert h1], ?_⟩
    rw [erase_insert h1]
    exact he

/-- The graph `toGraph (cubeEdges n)` is the hypercube `Q_n`: two vertices are adjacent iff they
differ in exactly one coordinate. -/
theorem cubeGraph_adj_iff {u v : Finset (Fin n)} :
    (toGraph (cubeEdges n)).Adj u v ↔ ∃ i, v = flipCoord i u := by
  constructor
  · intro h
    obtain ⟨i, hi, -⟩ := exists_of_toGraph_adj (subset_refl _) h
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    by_cases hi : i ∈ u
    · have h := toGraph_adj_of_mem (E := cubeEdges n) (notMem_erase i u)
        (mem_cubeEdges.2 (notMem_erase i u))
      rw [insert_erase hi] at h
      simpa [flipCoord, hi] using h.symm
    · simpa [flipCoord, hi] using toGraph_adj_of_mem (E := cubeEdges n) hi (mem_cubeEdges.2 hi)

/-- **Square-free equals `C₄`-free.** For `E ⊆ cubeEdges n`, no coordinate square is full in `E`
iff the graph `toGraph E` contains no copy of the 4-cycle. -/
theorem squareFree_iff_cycleGraph_free {E : Finset (Fin n × Finset (Fin n))}
    (hE : E ⊆ cubeEdges n) : SquareFree E ↔ (cycleGraph 4).Free (toGraph E) := by
  have adj : ∀ a b : Fin 4, a - b = 1 ∨ b - a = 1 → (cycleGraph 4).Adj a b :=
    fun a b h => cycleGraph_adj.2 h
  constructor
  · rintro hsf ⟨c⟩
    let v : Fin 4 → Finset (Fin n) := fun a => c.toHom a
    have hv : ∀ a b : Fin 4, (cycleGraph 4).Adj a b → (toGraph E).Adj (v a) (v b) :=
      fun a b h => c.toHom.map_rel' h
    obtain ⟨i, h1, e1⟩ := exists_of_toGraph_adj hE (hv 0 1 (adj 0 1 (by decide)))
    obtain ⟨j, h2, e2⟩ := exists_of_toGraph_adj hE (hv 1 2 (adj 1 2 (by decide)))
    obtain ⟨k, h3, e3⟩ := exists_of_toGraph_adj hE (hv 2 3 (adj 2 3 (by decide)))
    obtain ⟨l, h4, e4⟩ := exists_of_toGraph_adj hE (hv 3 0 (adj 3 0 (by decide)))
    have hinj : ∀ a b : Fin 4, v a = v b → a = b := fun a b h => c.injective h
    have hij : i ≠ j := by
      rintro rfl
      have : v 2 = v 0 := by rw [h2, h1, flip_flip]
      exact absurd (hinj _ _ this) (by decide)
    have hjk : j ≠ k := by
      rintro rfl
      have : v 3 = v 1 := by rw [h3, h2, flip_flip]
      exact absurd (hinj _ _ this) (by decide)
    obtain ⟨hk, hl⟩ : k = i ∧ l = j := by
      apply four_flips hij hjk
      rw [← h1, ← h2, ← h3, ← h4]
    rw [hk] at h3 e3
    rw [hl] at h4 e4
    -- the two `i`-edges and the two `j`-edges of the square
    have ei : (i, (v 0).erase i) ∈ E ∧ (i, flipCoord j ((v 0).erase i)) ∈ E := by
      refine ⟨e1, ?_⟩
      rw [← erase_flip_self i (v 0), ← erase_flip_of_ne hij, ← h1, ← h2]
      exact e3
    have ej : (j, (v 0).erase j) ∈ E ∧ (j, flipCoord i ((v 0).erase j)) ∈ E := by
      have h30 : v 3 = flipCoord j (v 0) := by rw [h4, flip_flip]
      refine ⟨?_, ?_⟩
      · rw [← erase_flip_self j (v 0), ← h30]
        exact e4
      · rw [← erase_flip_of_ne (Ne.symm hij), ← h1]
        exact e2
    obtain ⟨fi1, fi2⟩ := pair_of_flip (fun y => (i, y) ∈ E) j _ ei.1 ei.2
    obtain ⟨fj1, fj2⟩ := pair_of_flip (fun y => (j, y) ∈ E) i _ ej.1 ej.2
    rw [erase_right_comm] at fj1 fj2
    apply hsf i j (((v 0).erase i).erase j) hij
      (fun h => (mem_erase.1 (mem_of_mem_erase h)).1 rfl) (fun h => (mem_erase.1 h).1 rfl)
    exact ⟨fi1, fj1, fj2, fi2⟩
  · intro hfree i j x hij hi hj hfull
    obtain ⟨h1, h2, h3, h4⟩ := hfull
    apply hfree
    let f : Fin 4 → Finset (Fin n) := ![x, insert i x, insert j (insert i x), insert j x]
    have hji : j ∉ insert i x := by simp [Ne.symm hij, hj]
    have hij' : i ∉ insert j x := by simp [hij, hi]
    have a01 : (toGraph E).Adj (f 0) (f 1) := toGraph_adj_of_mem hi h1
    have a12 : (toGraph E).Adj (f 1) (f 2) := toGraph_adj_of_mem hji h3
    have a32 : (toGraph E).Adj (f 3) (f 2) := by
      have := toGraph_adj_of_mem hij' h4
      simpa [f, insert_comm] using this
    have a03 : (toGraph E).Adj (f 0) (f 3) := toGraph_adj_of_mem hj h2
    have sig : ∀ a : Fin 4, (decide (i ∈ f a), decide (j ∈ f a)) =
        ![(false, false), (true, false), (true, true), (false, true)] a := by
      intro a
      fin_cases a <;> simp [f, hi, hj, hij, Ne.symm hij]
    refine ⟨⟨⟨f, fun {a b} hab => ?_⟩, fun a b hab => ?_⟩⟩
    · rw [cycleGraph_adj] at hab
      have key : ∀ a b : Fin 4, a - b = 1 ∨ b - a = 1 →
          (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
          (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3) := by
        decide
      rcases key a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact a01
      · exact a01.symm
      · exact a12
      · exact a12.symm
      · exact a32.symm
      · exact a32
      · exact a03.symm
      · exact a03
    · have h' := (sig a).symm.trans ((congrArg (fun u => (decide (i ∈ u), decide (j ∈ u))) hab).trans
        (sig b))
      fin_cases a <;> fin_cases b <;> first | rfl | (simp at h')

end MathProofs.Erdos86.Barriers
