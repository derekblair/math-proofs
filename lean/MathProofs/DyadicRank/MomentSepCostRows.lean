import MathProofs.DyadicRank.MomentSepCostLabels

/-! Restore all universal vertices with their diagonal bits set.
Their rows coincide. Each ordinary row on the chosen side gains
exactly the same set of neighbours. -/
noncomputable section
namespace DyadicRank.MomentSep
open Finset
open MomentJoint (Universal)
open MomentTwin (Undirected augment)
open Route (Input)
variable {n : ℕ} {N : Input n} {S : Finset (Fin n)} {f : Fin n → Bool}
  {b : Bool} {x : Fin n}

def covered (S : Finset (Fin n)) (f : Fin n → Bool) (b : Bool) :=
  univ.filter fun x => x ∈ S ∨ f x = b

theorem hub_row (hh : ∀ u ∈ S, Universal N u) (hx : x ∈ S) (f : Fin n → Bool) (b : Bool) :
    (augment (side N S f b) (diagonal S) x).toFinset = covered S f b := by
  ext y
  by_cases hy : y = x
  · subst y
    simp [augment,diagonal,hx,covered]
  · simp [augment,diagonal,hx,hy,covered,mem_side,hh x hx y hy]

theorem ordinary_row (hu : Undirected N) (hh : ∀ u ∈ S, Universal N u) (hc : Closed N S f)
    (hx : x ∉ S) (hf : f x = b) :
    (augment (side N S f b) (diagonal S) x).toFinset = S ∪ (erase N S x).toFinset := by
  ext y
  by_cases hy : y ∈ S
  · have he := (hu y x).mp (hh y hy x (fun e => hx (e.symm ▸ hy)))
    simp [augment,diagonal,hx,hf,hy,mem_side,he]
  · have he (hm : y ∈ N x) : f y = b := (hc x y hm hx hy).symm.trans hf
    have ht : augment (side N S f b) (diagonal S) x = side N S f b x := by
      simp [augment,diagonal,hx]
    rw [ht,List.mem_toFinset,mem_side,mem_union,List.mem_toFinset]
    simp only [MomentSep.erase,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => Or.inr ⟨h.1,hx,hy⟩,fun h =>
      let hm := (h.resolve_left hy).1
      ⟨hm,Or.inr hf,Or.inr (he hm)⟩⟩

theorem row_pool (hu : Undirected N) (hh : ∀ u ∈ S, Universal N u) (hc : Closed N S f)
    (hx : x ∉ S) {A : Finset (Finset (Fin n))}
    (hr : ∀ y, y ∈ erase N S x → f x = b → (erase N S y).toFinset ∈ A) :
    ∀ y, y ∈ augment (side N S f b) (diagonal S) x →
      (augment (side N S f b) (diagonal S) y).toFinset ∈
        insert (covered S f b) (A.image fun R => S ∪ R) := by
  intro y hy
  by_cases he : y ∈ S
  · rw [hub_row hh he]
    exact mem_insert_self _ _
  · have hm : y ∈ side N S f b x := by simpa [augment,diagonal,hx] using hy
    obtain ⟨ha,hl,ht⟩ := (mem_side _ _ _ _ _ _).mp hm
    have hy' : y ∈ erase N S x := by simp [MomentSep.erase,ha,hx,he]
    rw [ordinary_row hu hh hc he (ht.resolve_left he)]
    exact mem_insert_of_mem (mem_image_of_mem (fun R => S ∪ R) (hr y hy' (hl.resolve_left hx)))

end DyadicRank.MomentSep
