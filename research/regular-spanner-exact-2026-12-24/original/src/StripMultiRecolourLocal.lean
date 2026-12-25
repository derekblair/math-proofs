import StripMultiRecolourChoice
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
noncomputable def recolourWeight (A:Fin n→Fin n→Bool) (W R X B:Finset (Fin n))
    (Q:Fin n→Fin n→Prop) (v:Fin n):ℤ :=
    ((nearOpposite A W (if v∈B then W\B else B) v).card:ℤ) -
      (W.filter (recolourAllowed A W R X B Q v)).card

theorem recolourWeight_local {A:Fin n→Fin n→Bool} {W R X B B':Finset (Fin n)}
    {Q:Fin n→Fin n→Prop} {v:Fin n} (hv:v∈W)
    (hB:B⊆W) (hB':B'⊆W) (hXB:X⊆B) (hXB':X⊆B')
    (hRB:Disjoint R B) (hRB':Disjoint R B')
    (hlocal:∀ u∈W,stripNear A W v u→(u∈B↔u∈B')) :
    recolourWeight A W R X B Q v=recolourWeight A W R X B' Q v := by
  unfold recolourWeight
  rw [recolour_weight_eq hv hB hXB hRB,recolour_weight_eq hv hB' hXB' hRB']
  have hvB:=hlocal v hv (Or.inl rfl)
  have heq : nearOpposite A W (if v∈B then W\B else B) v =
      nearOpposite A W (if v∈B' then W\B' else B') v := by
    ext u
    by_cases h:v∈B
    · have h':v∈B':=hvB.mp h
      simp only [nearOpposite,ite_eq_left h,ite_eq_left h',mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨hu,hnu⟩,hn⟩
        exact ⟨⟨hu,fun hh=>hnu ((hlocal u hu hn).mpr hh)⟩,hn⟩
      · rintro ⟨⟨hu,hnu⟩,hn⟩
        exact ⟨⟨hu,fun hh=>hnu ((hlocal u hu hn).mp hh)⟩,hn⟩
    · have h':v∉B':=fun hh=>h (hvB.mpr hh)
      simp only [nearOpposite,ite_eq_right h,ite_eq_right h',mem_filter]
      constructor
      · rintro ⟨hu,hn⟩; exact ⟨(hlocal u (hB hu) hn).mp hu,hn⟩
      · rintro ⟨hu,hn⟩; exact ⟨(hlocal u (hB' hu) hn).mpr hu,hn⟩
  rw [heq]
#print axioms recolourWeight_local

theorem recolourAllowed_ok {A:Fin n→Fin n→Bool} {W R X B:Finset (Fin n)}
    {Q:Fin n→Fin n→Prop}
    (hs:∀ x y,A x y=A y x) (hQ:∀ v∈W,∀ u∈W,Q v u↔Q u v)
    (hAQ:∀ v∈W,∀ u∈W,A v u=true→Q v u)
    (hXB:X⊆B) (hRB:Disjoint R B) :
    (∀ v∈W,∀ u∈W,recolourAllowed A W R X B Q v u↔recolourAllowed A W R X B Q u v) ∧
    (∀ v∈W,¬recolourAllowed A W R X B Q v v) ∧
    (∀ v∈W,∀ u∈W,recolourAllowed A W R X B Q v u→A v u=false) ∧
    (∀ v∈W,∀ u∈W,((v∈B∧u∉B)∨(u∈B∧v∉B))→ recolourAllowed A W R X B Q v u→stripNear A W v u) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv u hu
    unfold recolourAllowed
    have hq:=hQ v hv u hu
    have hn:stripNear A W v u↔stripNear A W u v := ⟨stripNear_symm hs,stripNear_symm hs⟩
    tauto
  · intro v hv; simp [recolourAllowed]
  · intro v hv u hu h
    have hq:=h.2.1
    cases hh:A v u
    · rfl
    · exact (hq (hAQ v hv u hu hh)).elim
  · intro v hv u hu hc hh
    rcases hh.2.2 with ⟨hvr,hur⟩|⟨hvx,hux⟩|h
    · rcases hc with h|h
      · exact (Finset.disjoint_left.mp hRB hvr h.1).elim
      · exact (Finset.disjoint_left.mp hRB hur h.1).elim
    · rcases hc with h|h
      · exact (h.2 (hXB hux)).elim
      · exact (h.2 (hXB hvx)).elim
    · exact h.2
#print axioms recolourAllowed_ok
end WindowStructure
