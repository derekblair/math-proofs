import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import MathProofs.DyadicRank.MomentShoreSplice

/-! The two grouping keys are the roles placed on the left and
the reports for both sides. Every fiber is a Cartesian product. -/
noncomputable section
namespace DyadicRank.MomentShore
open Finset
open scoped Classical
variable {I V R : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] [CommRing R]
variable {v : V} {N : V → List V} {E : I → I → Prop} {A B : Finset I}
variable {M : I → V → Prop} {s t : Finset V} {u : I → Finset V}

set_option maxHeartbeats 800000 in
theorem fiber (z : I × V → R) (hd : Disjoint s t) (hb : B ⊆ A)
    (hu : u ∈ slates N s t B (A \ B)) :
    (∑ f ∈ (placements v N E (s ∪ t) A M).filter (fun f => side A s f = B)
      with report N s t B (A \ B) f = u, ∏ i ∈ A, z (i,f i)) =
    mass z v N E s B (child N E M t (A \ B) u) *
      mass z v N E t (A \ B) (child N E M s B u) := by
  unfold mass
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← sum_product']
  symm
  refine sum_bij (fun fg _ => splice B fg.1 fg.2) ?_ ?_ ?_ ?_
  · rintro ⟨f,g⟩ h
    rw [mem_product,mem_placements,mem_placements] at h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_placements _ _ _ _ _ _ _).mpr
      (splice_fits hd hb h.1 h.2),splice_side hd hb h.1 h.2⟩,splice_report hu h.1 h.2⟩
  · rintro ⟨f,g⟩ h ⟨f',g'⟩ h' he
    rw [mem_product,mem_placements,mem_placements] at h h'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · by_cases hi : i ∈ B
      · simpa only [splice,ite_eq_left hi] using congrFun he i
      · exact (h.1.idle i hi).trans (h'.1.idle i hi).symm
    · by_cases hi : i ∈ B
      · have hi' : i ∉ A \ B := fun e => (mem_sdiff.mp e).2 hi
        exact (h.2.idle i hi').trans (h'.2.idle i hi').symm
      · simpa only [splice,ite_eq_right hi] using congrFun he i
  · intro f hf
    rw [mem_filter,mem_filter,mem_placements] at hf
    obtain ⟨hl,hr⟩ := cut_pair hf.1.1 hf.1.2 hf.2
    refine ⟨(trim v B f,trim v (A \ B) f),mem_product.mpr
      ⟨(mem_placements _ _ _ _ _ _ _).mpr hl,(mem_placements _ _ _ _ _ _ _).mpr hr⟩,?_⟩
    funext i
    by_cases hi : i ∈ B
    · simp only [splice,trim,ite_eq_left hi]
    · by_cases ha : i ∈ A
      · simp only [splice,trim,ite_eq_right hi,ite_eq_left (mem_sdiff.mpr ⟨ha,hi⟩)]
      · simp [splice,trim,hi,ha,hf.1.1.idle i ha]
  · rintro ⟨f,g⟩ _
    obtain ⟨he,hd'⟩ := partition hb
    symm
    calc
      _ = ∏ i ∈ B ∪ (A \ B), z (i,splice B f g i) := by rw [he]
      _ = _ := by
        rw [prod_union hd']
        exact congrArg₂ (· * ·)
          (prod_congr rfl fun i hi => by simp only [splice,ite_eq_left hi])
          (prod_congr rfl fun i hi => by simp only [splice,ite_eq_right (mem_sdiff.mp hi).2])

theorem split_mass (z : I × V → R) (v : V) (N : V → List V) (E : I → I → Prop)
    (A : Finset I) (M : I → V → Prop) (hd : Disjoint s t) :
    mass z v N E (s ∪ t) A M =
      ∑ B ∈ A.powerset, ∑ u ∈ slates N s t B (A \ B),
        mass z v N E s B (child N E M t (A \ B) u) *
        mass z v N E t (A \ B) (child N E M s B u) := by
  let P := placements v N E (s ∪ t) A M
  have h (f : I → V) (_ : f ∈ P) : side A s f ∈ A.powerset :=
    mem_powerset.mpr (filter_subset _ _)
  rw [mass,← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun B hb => ?_
  have hr (f : I → V) (hf : f ∈ P.filter (fun f => side A s f = B)) :
      report N s t B (A \ B) f ∈ slates N s t B (A \ B) := by
    obtain ⟨hp,he⟩ := mem_filter.mp hf
    obtain ⟨hl,ht⟩ := sites ((mem_placements _ _ _ _ _ _ _).mp hp) he
    exact listed hl ht
  rw [← sum_fiberwise_of_maps_to hr]
  exact sum_congr rfl fun _ hu => fiber z hd (mem_powerset.mp hb) hu

end DyadicRank.MomentShore
