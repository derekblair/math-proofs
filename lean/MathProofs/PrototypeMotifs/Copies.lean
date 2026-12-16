import MathProofs.PrototypeMotifs.Pattern
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-! Copies are orbits of injective embeddings, so distinct choices of
edges on the same image are retained for the ordinary count. -/
namespace PrototypeMotifs
open Finset
noncomputable section
variable {V : Type} {n : ℕ} (P : Pattern n)

def autos := univ.filter fun e : Equiv.Perm (Fin n) => ∀ i j, P.edge (e i) (e j) = P.edge i j

theorem aut_iff (e : Equiv.Perm (Fin n)) :
    e ∈ autos P ↔ ∀ i j, P.edge (e i) (e j) = P.edge i j := by simp [autos]

theorem aut_id : Equiv.refl _ ∈ autos P := (aut_iff _ _).mpr fun _ _ => rfl

theorem aut_pos : 0 < (autos P).card := card_pos.mpr ⟨_,aut_id P⟩

theorem aut_symm {e : Equiv.Perm (Fin n)} (a : e ∈ autos P) : e.symm ∈ autos P := by
  apply (aut_iff _ _).mpr
  intro i j
  simpa using ((aut_iff _ _).mp a (e.symm i) (e.symm j)).symm

theorem aut_trans {e f : Equiv.Perm (Fin n)} (a : e ∈ autos P) (b : f ∈ autos P) :
    e.trans f ∈ autos P := by
  apply (aut_iff _ _).mpr
  intro i j
  exact ((aut_iff _ _).mp b _ _).trans ((aut_iff _ _).mp a _ _)

theorem relabel {G : Host V} {z : Fin n → V} {ind : Bool} (h : Emb G P ind z)
    {e : Equiv.Perm (Fin n)} (a : e ∈ autos P) : Emb G P ind (z ∘ e) := by
  have t := (aut_iff _ _).mp a
  exact ⟨h.1.comp e.injective,fun i j p => h.2.1 _ _ (by rw [t]; exact p),
    fun u i j p => by rw [← t i j]; exact h.2.2 u _ _ p⟩

variable [DecidableEq V]

def orbit (z : Fin n → V) := (autos P).image fun (e : Equiv.Perm (Fin n)) => z ∘ e

theorem orbit_size {z : Fin n → V} (h : Function.Injective z) :
    (orbit P z).card = (autos P).card := by
  apply card_image_iff.mpr
  intro e _ f _ p
  exact Equiv.ext (fun i => h (congrFun p i))

theorem orbit_sub {z : Fin n → V} {e : Equiv.Perm (Fin n)} (a : e ∈ autos P) :
    orbit P (z ∘ e) ⊆ orbit P z := by
  intro y p
  obtain ⟨f,b,rfl⟩ := mem_image.mp p
  exact mem_image.mpr ⟨f.trans e,aut_trans P b a,rfl⟩

theorem orbit_eq {z : Fin n → V} {e : Equiv.Perm (Fin n)} (a : e ∈ autos P) :
    orbit P (z ∘ e) = orbit P z := by
  apply Subset.antisymm (orbit_sub P a)
  have t := orbit_sub P (z := z ∘ e) (aut_symm P a)
  simpa [Function.comp_def] using t

variable [Fintype V] (G : Host V) (ind : Bool)

open scoped Classical in
def labelled := univ.filter (Emb G P ind)

omit [DecidableEq V] in
@[simp] theorem labelled_iff (z : Fin n → V) : z ∈ labelled P G ind ↔ Emb G P ind z := by
  simp [labelled]

def copies := ((labelled P G ind).image (orbit P)).card

theorem fiber {z : Fin n → V} (h : Emb G P ind z) :
    ((labelled P G ind).filter fun y => orbit P y = orbit P z) = orbit P z := by
  ext y
  constructor
  · intro hy
    rw [← (mem_filter.mp hy).2]
    exact mem_image.mpr ⟨_,aut_id P,rfl⟩
  · intro hy
    obtain ⟨e,a,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨(labelled_iff _ _ _ _).mpr (relabel P h a),orbit_eq P a⟩

theorem orbit_count : (labelled P G ind).card = copies P G ind * (autos P).card := by
  let s := labelled P G ind
  calc
    _ = ∑ _ ∈ s, 1 := by simp [s]
    _ = ∑ u ∈ s.image (orbit P), ∑ _z ∈ s with orbit P _z = u, 1 :=
      (sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem (orbit P) hz) (fun _ => 1)).symm
    _ = ∑ _ ∈ s.image (orbit P), (autos P).card := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      have e := (labelled_iff _ _ _ _).mp hz
      simp [s,fiber P G ind e,orbit_size P e.1]
    _ = _ := by simp [copies,s]

end
end PrototypeMotifs
