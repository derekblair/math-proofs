import StripMultiRecolourSwap
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem recolour_partner_local {K:Type*} [DecidableEq K] (T:Finset (Fin n))
    (L:Fin n→K) (Q:Fin n→Fin n→Prop) (v:Fin n) {k:K}
    (h:∀ u∈T,Q v u→L u=k) :
    T.filter (Q v)=(T.filter (fun u=>L u=k)).filter (Q v) := by
  ext u
  simp only [mem_filter]
  exact ⟨fun h'=>⟨⟨h'.1,h u h'.1 h'.2⟩,h'.2⟩,fun h'=>⟨h'.1.1,h'.2⟩⟩
theorem recolour_partner_reciprocal (R Y:Finset (Fin n))
    (Q:Fin n→Fin n→Prop) (hQ:∀ v∈R,∀ u∈Y,Q v u↔Q u v) :
    (∑ v∈R,(Y.filter (Q v)).card)=(∑ v∈Y,(R.filter (Q v)).card) := by
  calc
    _ = ∑ v∈R,∑ u∈Y,(if Q v u then 1 else 0) := by
      apply sum_congr rfl
      intro v hv
      rw [←sum_filter,←card_eq_sum_ones]
    _ = ∑ u∈Y,∑ v∈R,(if Q v u then 1 else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u hu
      calc
        _ = ∑ v∈R,(if Q u v then 1 else 0) := by
          apply sum_congr rfl
          intro v hv
          rw [hQ v hv u hu]
        _ = _ := by rw [←sum_filter,←card_eq_sum_ones]
#print axioms recolour_partner_local
#print axioms recolour_partner_reciprocal
end WindowStructure
