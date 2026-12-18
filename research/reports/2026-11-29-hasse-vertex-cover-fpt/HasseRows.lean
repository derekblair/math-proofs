import GapTupleCoefficients
import TypeWordLabeling

/-! Reindex the product of the actual gap series by named slots.
There is one ordered word per slot, and population counts are
sums over all its positions. -/
namespace HasseCounting
open GapTupleCoefficients TypeWordLabeling

variable {K T : Type}

def packRows (f : K → List T) : (l : List K) → Raw T l
  | [] => PUnit.unit
  | a::l => (f a,packRows f l)

theorem pack_eq (f g : K → List T) (l : List K) :
    packRows f l = packRows g l ↔ ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => exact iff_of_true rfl (by simp)
  | cons i l ih =>
    change (f i,packRows f l) = (g i,packRows g l) ↔ _
    simp [ih]

theorem pack_surj [DecidableEq K] (l : List K) (h : l.Nodup) :
    Function.Surjective (fun f : K → List T => packRows f l) := by
  induction l with
  | nil =>
    intro x
    exact ⟨fun _ => [],Subsingleton.elim (α := PUnit) _ x⟩
  | cons i l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    intro x
    obtain ⟨f,hf⟩ := ih nd x.2
    refine ⟨Function.update f i x.1,?_⟩
    apply Prod.ext
    · exact Function.update_self ..
    have e : packRows (Function.update f i x.1) l = packRows f l :=
      (pack_eq _ _ _).mpr fun j hj => Function.update_of_ne (by rintro rfl; contradiction) _ _
    exact e.trans hf

theorem pack_permitted (a : K → T → Bool) (f : K → List T) (l : List K) :
    permitted a l (packRows f l) ↔ ∀ i ∈ l, ∀ t ∈ f i, a i t = true := by
  induction l <;> simp_all [permitted,packRows]

theorem pack_pop [DecidableEq T] [Fintype T] (f : K → List T) (l : List K) (t : T) :
    population l (packRows f l) t = (l.map fun i => (f i).count t).sum := by
  induction l <;> simp_all [packRows,population]

variable [Fintype K]

def Spot (w : K → List T) := Σ i, Fin (w i).length

instance spotsFinite (w : K → List T) : Fintype (Spot w) :=
  inferInstanceAs (Fintype (Σ i, Fin (w i).length))

instance spotsEq [DecidableEq K] (w : K → List T) : DecidableEq (Spot w) :=
  inferInstanceAs (DecidableEq (Σ i, Fin (w i).length))

def letter (w : K → List T) (p : Spot w) := (w p.1).get p.2

variable [DecidableEq T]

theorem count_spots (w : K → List T) (t : T) :
    Fintype.card (Fiber (letter w) t) = ∑ i, (w i).count t := by
  rw [Fintype.card_subtype,Finset.card_filter]
  change (∑ p : (Σ i, Fin (w i).length), if (w p.1).get p.2 = t then 1 else 0) = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter]
  exact Fin.card_filter_univ_eq_vector_get_eq_count t (⟨w i,rfl⟩ : List.Vector T (w i).length)

def Typed (a : K → T → Bool) (N : Pop T) :=
  {w : K → List T // (∀ i, ∀ t ∈ w i, a i t = true) ∧
    ∀ t, Fintype.card (Fiber (letter w) t) = N t}

noncomputable def rowsEquiv [DecidableEq K] [Fintype T] (a : K → T → Bool) (N : Pop T) (l : List K)
    (nd : l.Nodup) (full : ∀ i, i ∈ l) :
    Typed a N ≃ Tuples a l N := by
  let e : (K → List T) ≃ Raw T l := Equiv.ofBijective (fun f => packRows f l)
    ⟨fun f g h => funext (fun i => (pack_eq f g l).mp h i (full i)),pack_surj l nd⟩
  refine e.subtypeEquiv ?_
  intro w
  change _ ↔ permitted a l (packRows w l) ∧ population l (packRows w l) = N
  have hu : l.toFinset = Finset.univ := by ext i; simp [full]
  have h (t : T) : population l (packRows w l) t = Fintype.card (Fiber (letter w) t) := by
    rw [pack_pop,count_spots,← hu, List.sum_toFinset _ nd]
  simp only [pack_permitted,full,forall_true_left,Finsupp.ext_iff,h]

end HasseCounting
