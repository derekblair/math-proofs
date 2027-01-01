import MathProofs.Erdos151.RamseyContactTests

/-! Restore a saturated short layer and count both neighborhoods.
The mark with five entries is itself a degree-six root. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)}
  {a b w : Fin 6} {z : Fin 34}

local notation "W" => Fin 34 ⊕ Option (Fin 6)
local notation "pt" => @Sum.inl (Fin 34) (Option (Fin 6))
local notation "tag" => @Sum.inr (Fin 34) (Option (Fin 6))
local notation "root" => tag none
local notation "mark" => (fun a : Fin 6 => tag (some a))

variable {X : Fin 34 → Finset (Fin 34)}

theorem Frozen.saturated (r : ResidualGraph 118 134 X)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (pos : ∀ x, 0 < (L x).card) : Saturated (rebuild r L) univ 9 := by
  have near (v : W) (ne : root ≠ v) (no : ¬ (rebuild r L).Adj root v) :
      ∃ y ∈ (univ : Finset W), (rebuild r L).Adj root y ∧ (rebuild r L).Adj v y := by
    rcases v with x|(_|i)
    · obtain ⟨i,m⟩ := card_pos.mp (pos x)
      exact ⟨mark i,mem_univ _,trivial,m⟩
    · exact (ne rfl).elim
    exact (no trivial).elim
  refine ⟨rebuild_thin ok r,?_⟩
  intro x y u v ne no
  by_cases a : x = root
  · subst x
    exact near y ne no
  by_cases b : y = root
  · subst y
    obtain ⟨z,m,p,q⟩ := near x ne.symm fun e => no e.symm
    exact ⟨z,m,q,p⟩
  exact rebuild_cover ok r u v a b ne no

theorem Frozen.root_mass (r : ResidualGraph 118 134 X)
    (h : Thin (rebuild r L) univ 9) :
    mass (rebuild r L) univ = (∑ i, (X i).card) + 2 * ((∑ i, (L i).card) + 6) := by
  have nb : neighborsIn (rebuild r L) univ root = univ.image mark := by
    ext u
    rcases u with x|(_|b) <;> simp [mem_neighbors,rebuild,edges]
  have inj : Function.Injective mark := fun _ _ e => Option.some.inj (Sum.inr.inj e)
  have t := h.mass_split (mem_univ root)
  rw [(root_data r L).2,rowsum,nb,sum_image inj.injOn,sum_congr rfl
    (fun a _ => mark_degree r L a),sum_add_distrib,sum_rows,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin] at t
  omega

theorem Frozen.opposite_sum (r : ResidualGraph 118 134 X) (L : Fin 34 → Finset (Fin 6))
    (w : Fin 6) :
    rowsum (rebuild r L) univ (mark w) =
      6 + ∑ x ∈ row L w, ((X x).card + (L x).card) := by
  have nb : neighborsIn (rebuild r L) univ (mark w) = insert root ((row L w).image pt) := by
    ext u
    rcases u with x|(_|b) <;> simp [mem_neighbors,rebuild,edges,row]
  rw [rowsum,nb,sum_insert (by simp),sum_image Sum.inl_injective.injOn,(root_data r L).1]
  congr 1
  apply sum_congr rfl
  intro x _
  have rowx : neighborsIn (rebuild r L) univ (pt x) =
      (X x).image pt ∪ (L x).image mark := by
    ext u
    rcases u with y|(_|b) <;> simp [mem_neighbors,rebuild,edges]
  have dis : Disjoint ((X x).image pt) ((L x).image mark) := by
    apply disjoint_left.mpr
    intro v u m
    obtain ⟨_,_,rfl⟩ := mem_image.mp u
    simp at m
  have inj : Function.Injective mark := fun _ _ e => Option.some.inj (Sum.inr.inj e)
  rw [rowx,card_union_of_disjoint dis,card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ inj]

set_option synthInstance.maxSize 2048 in
theorem Frozen.widen {b : ℕ} (small : b ≤ 130)
    (ok : layerTest 9 6 30 117 b X L = true) :
    layerTest 9 6 30 117 130 X L = true := by
  unfold layerTest at *
  rw [decide_eq_true_eq] at ok ⊢
  obtain ⟨d,e,p,c,w,r,l,u,i⟩ := ok
  exact ⟨d,e,p,c,w,r,l,by omega,i⟩

end Erdos151
