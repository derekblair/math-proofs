import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

namespace Residual48

def Independent {V : Type*} (A : V → V → Prop) (I : Finset V) : Prop :=
  ∀ ⦃u v⦄, u ∈ I → v ∈ I → u ≠ v → ¬ A u v

/-- Abstract 48-vertex residual Ramsey-to-neighborhood step, on the
actual graph relation. The published Ramsey result is a named input. -/
theorem seven_neighbors
    {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) [DecidableRel A]
    (sym : ∀ ⦃u v⦄, A u v → A v u) (irr : ∀ u, ¬ A u u)
    (order48 : Fintype.card V = 48)
    (ramsey41 : ∀ S : Finset V, S.card = 41 →
      ∃ I : Finset V, I ⊆ S ∧ I.card = 10 ∧ Independent A I)
    (no11 : ∀ I : Finset V, I.card = 11 → ¬ Independent A I)
    (v : V) : 7 ≤ ((Finset.univ : Finset V).filter (A v)).card := by
  let D : Finset V := Finset.univ.filter (A v)
  change 7 ≤ D.card
  by_contra hn
  have vnot : v ∉ D := by simpa [D] using irr v
  let S : Finset V := Finset.univ \ insert v D
  have hS : S.card = 48 - (D.card + 1) := by
    dsimp [S]
    rw [Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, order48, Finset.card_insert_of_notMem vnot]
  have enough : 41 ≤ S.card := by omega
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨I, hIT, hI, indepI⟩ := ramsey41 T hT
  have hIS : I ⊆ S := hIT.trans hTS
  have hNot (x : V) (hx : x ∈ I) : x ≠ v ∧ ¬ A v x := by
    have h := Finset.mem_sdiff.mp (hIS hx)
    have h' := h.2
    simp [D] at h'
    exact h'
  have hnv : v ∉ I := fun hv => (hNot v hv).1 rfl
  have h11 : (insert v I).card = 11 := by
    rw [Finset.card_insert_of_notMem hnv, hI]
  apply no11 (insert v I) h11
  intro x y hx hy hxy
  rcases Finset.mem_insert.mp hx with rfl | hxi
  · rcases Finset.mem_insert.mp hy with rfl | hyi
    · exact (hxy rfl).elim
    · exact (hNot y hyi).2
  · rcases Finset.mem_insert.mp hy with rfl | hyi
    · exact fun h => (hNot x hxi).2 (sym h)
    · exact indepI hxi hyi hxy

/-- Counting actual deletion-set overlap saves four vertices. -/
theorem deletion_union_at_most_sixteen {V : Type*} [DecidableEq V]
    (Db Dv : Finset V) (hb : Db.card ≤ 10) (hv : Dv.card ≤ 10)
    (overlap : 4 ≤ (Db ∩ Dv).card) : (Db ∪ Dv).card ≤ 16 := by
  have cardinal := Finset.card_union_add_card_inter Db Dv
  omega

/-- Local combined-degree contradiction at the active retained vertex. -/
theorem residual_degree_impossible
    (red blue residual lone : Nat) (hr : 7 ≤ red) (hb : 7 ≤ blue)
    (hq : residual ≤ 9) (hl : lone ≤ 4)
    (hSum : red + blue = residual + lone) : False := by omega

/-- The one-anchor cut contradiction needs no protected core neighbor.
Mantel gives inside ≤ 19; the active support contributes ≥ 21. -/
theorem universal_anchor_cut_impossible
    (k extra crossing inside : Nat)
    (capacity : 7*k + extra ≤ 100) (cutUpper : crossing ≤ k + extra)
    (mantel : inside ≤ 19)
    (supportDegree : 8*21 ≤ 8*k + 2*inside + crossing) : False := by omega

#print axioms seven_neighbors
#print axioms deletion_union_at_most_sixteen
#print axioms residual_degree_impossible
#print axioms universal_anchor_cut_impossible
end Residual48
