import StripMultiRecolourLocal
open Finset Classical GraphClassRows
namespace WindowStructure
variable {n:ℕ}
theorem recolourWeight_uniform_out {A:Fin n→Fin n→Bool} {W R X:Finset (Fin n)}
    {Q:Fin n→Fin n→Prop} {v:Fin n}
    (hv:v∈W) (hX:X⊆W) (hRX:Disjoint R X) (hvX:v∉X)
    (hn:∀ u∈X,Q v u→stripNear A W v u) :
    recolourWeight A W R X X Q v =
      ((X.filter (Q v)).card:ℤ)-
      (W.filter (fun u=>v≠u∧¬Q v u∧v∈R∧u∈R)).card := by
  unfold recolourWeight
  rw [recolour_weight_eq hv hX (Subset.rfl) hRX]
  simp only [ite_eq_right hvX,nearOpposite,filter_filter]
  have heq : X.filter (fun u=>stripNear A W v u ∧ Q v u)=X.filter (Q v) := by
    ext u
    simp only [mem_filter]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hn u h.1 h.2,h.2⟩⟩
  rw [heq]
  have ho : W.filter (fun u=>v≠u ∧ ¬Q v u ∧ (v∈R ∧ u∈R ∨ v∈X ∧ u∈X)) =
      W.filter (fun u=>v≠u∧¬Q v u∧v∈R∧u∈R) := by
    ext u; simp [hvX]
  rw [ho]
#print axioms recolourWeight_uniform_out

theorem recolourWeight_uniform_double {A:Fin n→Fin n→Bool} {W R X:Finset (Fin n)}
    {Q:Fin n→Fin n→Prop} {v:Fin n} {p:ℕ}
    (hv:v∈W) (hX:X⊆W) (hRX:Disjoint R X) (hvX:v∉X) (hvR:v∉R)
    (hcap:(X.filter (Q v)).card≤p) :
    0≤recolourWeight A W R X X Q v ∧ recolourWeight A W R X X Q v≤p := by
  unfold recolourWeight
  rw [recolour_weight_eq hv hX (Subset.rfl) hRX]
  simp only [nearOpposite,filter_filter,hvX,hvR,false_and,or_false,and_false,filter_false,card_empty,Int.ofNat_zero,sub_zero]
  constructor
  · positivity
  · exact_mod_cast (show (X.filter (fun u=>stripNear A W v u∧Q v u)).card≤p from
      (card_le_card (by intro u hu; exact mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.2⟩)).trans hcap)
#print axioms recolourWeight_uniform_double
end WindowStructure
