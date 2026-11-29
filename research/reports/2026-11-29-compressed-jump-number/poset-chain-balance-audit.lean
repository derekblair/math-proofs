import Mathlib.Data.Sym.NatCard
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic

namespace ChainBalanceCertificate

def score (E x : ℕ) : ℕ := min x (E - x)

theorem crossing_candidate {M : ℕ → ℕ} {E N h : ℕ}
    (mono : Monotone M) (lo : h ≤ N + 1) (pos : 0 < h)
    (high : E ≤ 2 * M h)
    (low : 2 * M (h - 1) < E)
    (stop : M (N + 1) = E)
    {j : ℕ} (hj : 1 ≤ j ∧ j ≤ N) :
    ∃ c, (c = h ∨ c = h - 1) ∧ 1 ≤ c ∧ c ≤ N ∧
      score E (M j) ≤ score E (M c) := by
  by_cases hjs : j < h
  · have hm : M j ≤ M (h - 1) := mono (by omega)
    have he : M (h - 1) ≤ E - M (h - 1) := by omega
    refine ⟨h - 1, Or.inr rfl, by omega, by omega, ?_⟩
    exact (min_le_left _ _).trans (by simpa [score, min_eq_left he] using hm)
  · have hm : M h ≤ M j := mono (by omega)
    have he : E - M h ≤ M h := by omega
    refine ⟨h, Or.inl rfl, by omega, by omega, ?_⟩
    exact (min_le_right _ _).trans (by simpa [score, min_eq_right he] using Nat.sub_le_sub_left hm E)

/-- Nondecreasing lists of d gap indices out of m possible gaps. -/
def GapLists (m d : ℕ) :=
  { l : List (Fin m) // l.length = d ∧ l.Pairwise (· ≤ ·) }

def sortedGapLists (m d : ℕ) : Sym (Fin m) d ≃ GapLists m d where
  toFun a := ⟨(a : Multiset (Fin m)).sort, by
    exact ⟨by simp, Multiset.pairwise_sort _ _⟩⟩
  invFun a := ⟨(a.1 : Multiset (Fin m)), a.2.1⟩
  left_inv a := Subtype.ext (Multiset.sort_eq _ _)
  right_inv a := Subtype.ext (by
    change (a.1 : Multiset (Fin m)).sort = a.1
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ a.2.2)

theorem band_multisets (m d : ℕ) :
    Nat.card (GapLists m d) = (m + d - 1).choose d := by
  rw [← Nat.card_congr (sortedGapLists m d), Sym.natCard_sym_eq_choose, Nat.card_fin]

#print axioms crossing_candidate
#print axioms band_multisets
end ChainBalanceCertificate
