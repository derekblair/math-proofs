import MathProofs.Erdos151.RamseyWindow112

/-! A column missed by the seven independent rows can join all of
them. After that, at most one private column per row avoids it. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Quiet111
open Parity104

variable {A : SimpleGraph V} {S N D L : Finset V} {x y : V}

private theorem tally {T U : Finset V} (sub : T ⊆ U) :
    (∑ x ∈ U, if x ∈ T then 1 else 0) = T.card := by
  rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]

theorem Extension.low_count (h : Extension A S N D L) :
    L.card = 7 ∧ links A L S = 42 := by
  have len := sum_congr rfl h.length
  rw [sum_add_distrib,tally h.small,h.two,sum_const,smul_eq_mul,h.rows,
    ← links,links_flip] at len
  have all := sum_congr rfl h.column
  rw [sum_add_distrib,sum_add_distrib,tally h.inside,← mass,h.edges,
    ← links,sum_const,smul_eq_mul,h.size] at all
  have n : L.card = 7 := by omega
  have u : links A L N = 7 := by
    rw [links_flip,links,sum_congr rfl h.unique,sum_const,smul_eq_mul,h.rows]
  have low := sum_congr (s₁ := L) rfl fun x i => h.column x (h.inside i)
  rw [sum_add_distrib,sum_add_distrib,tally (Subset.refl L),
    ← links,← links,u,sum_const,smul_eq_mul,n] at low
  exact ⟨n,by omega⟩

private theorem absent (miss : (neighborsIn A N x).card = 0) (z) (j : z ∈ N) :
    ¬ A.Adj x z := by
  intro e
  exact (card_pos.mpr (show (neighborsIn A N x).Nonempty from
    ⟨z,mem_neighbors.mpr ⟨j,e⟩⟩)).ne' miss

-- Keep the decidable equality of Fin 34 on both inserts.
private theorem add_column {T : Finset V} (ind : Independent A T)
    (avoid : ∀ v ∈ T, ¬ A.Adj x v) : Independent A (insert x T) := by
  intro v w i j e
  rcases mem_insert.mp i with a|a <;> rcases mem_insert.mp j with b|b
  · exact e.ne (a.trans b.symm)
  · subst v
    exact avoid w b e
  · subst w
    exact avoid v a e.symm
  exact ind a b e

theorem Extension.missed_edge (h : Extension A S N D L)
    (i : x ∈ S) (j : y ∈ S) (ne : x ≠ y)
    (a : (neighborsIn A N x).card = 0) (b : (neighborsIn A N y).card = 0) :
    A.Adj x y := by
  by_contra no
  have ind := add_column h.free (absent b)
  have sub : insert x (insert y N) ⊆ S ∪ N :=
    insert_subset (mem_union_left _ i) (insert_subset (mem_union_left _ j) subset_union_right)
  have le := h.cap.cap _ sub (add_column (x := x) ind (by
    intro z t
    rcases mem_insert.mp t with rfl|u
    · exact no
    exact absent a z u))
  have out : x ∉ insert y N := by
    simp [ne,disjoint_left.mp h.dis i]
  rw [card_insert_of_notMem out,card_insert_of_notMem (disjoint_left.mp h.dis j),
    h.rows] at le
  omega

/-- Among all columns with just one row contact, at most seven can
avoid a fixed missed column. The bound also works for a subset. -/
theorem Extension.private_bound (h : Extension A S N D L)
    (i : x ∈ S) (miss : (neighborsIn A N x).card = 0)
    {T : Finset V} (sub : T ⊆ S) (one : ∀ v ∈ T, (neighborsIn A N v).card = 1) :
    T.card ≤ (neighborsIn A T x).card + 7 := by
  let P := T \ neighborsIn A T x
  have part : P ⊆ T := sdiff_subset
  have only {a v} (j : a ∈ N) (k : v ∈ neighborsIn A P a) :
      (neighborsIn A N v) = {a} := by
    obtain ⟨m,e⟩ := mem_neighbors.mp k
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨j,e.symm⟩))
      (by rw [one v (part m),card_singleton])).symm
  have per (a) (j : a ∈ N) : (neighborsIn A P a).card ≤ 1 := by
    let R := neighborsIn A P a
    have inside : R ⊆ P := filter_subset _ _
    have cols := inside.trans (part.trans sub)
    have free : Independent A R := by
      intro v w k l
      exact h.cap.tf (mem_union_right _ j) (mem_union_left _ (cols k))
        (mem_union_left _ (cols l)) (mem_neighbors.mp k).2 (mem_neighbors.mp l).2
    have out : x ∉ R := fun k => absent miss a j (mem_neighbors.mp k).2.symm
    have avoid (v) (k : v ∈ R) : ¬ A.Adj x v :=
      fun e => (mem_sdiff.mp (inside k)).2 (mem_neighbors.mpr ⟨part (inside k),e⟩)
    have left := add_column free avoid
    have rows : N.erase a ⊆ N := erase_subset _ _
    have cross {v w} (k : v ∈ insert x R) (l : w ∈ N.erase a) (e : A.Adj v w) : False := by
      rcases mem_insert.mp k with rfl|m
      · exact absent miss w (rows l) e
      have hit : w ∈ neighborsIn A N v := mem_neighbors.mpr ⟨rows l,e⟩
      rw [only j m] at hit
      exact (mem_erase.mp l).1 (mem_singleton.mp hit)
    have both : Independent A (insert x R ∪ N.erase a) := by
      intro v w k l e
      rcases mem_union.mp k with c|c <;> rcases mem_union.mp l with d|d
      · exact left c d e
      · exact cross c d e
      · exact cross d c e.symm
      exact h.free (rows c) (rows d) e
    have inc := insert_subset i cols
    have le := h.cap.cap _ (union_subset_union inc rows) both
    have dis : Disjoint (insert x R) (N.erase a) :=
      disjoint_left.mpr fun _ k l => disjoint_left.mp h.dis (inc k) (rows l)
    rw [card_union_of_disjoint dis,card_insert_of_notMem out,
      card_erase_of_mem j,h.rows] at le
    change R.card ≤ 1
    omega
  have many := sum_le_sum per
  rw [← links,links_flip,links,sum_congr rfl (fun v k => one v (part k)),
    sum_const,smul_eq_mul,mul_one,sum_const,smul_eq_mul,h.rows] at many
  unfold P at many
  rw [card_sdiff_of_subset (show neighborsIn A T x ⊆ T from filter_subset _ _)] at many
  omega

end Erdos151.Quiet111
