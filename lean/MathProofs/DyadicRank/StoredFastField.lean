import MathProofs.DyadicRank.StoredFastFieldScan

/-! The masked integer matrix controls every characteristic. Its
rational rank bounds the field scan even when modular reduction
loses pivots. Only the field factors are lifted to dual inputs. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset
open Hier (mapStrip map_entry)
open StoredCut (Low RingAt rank liftField constant)
open Sparse (edge host)
variable {n b q : ℕ}

def integerCut (N : Fin n → List (Fin n)) (s t : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun x y => if x ∈ s ∧ y ∈ t ∧ y ∈ N x then 1 else 0

theorem integerCut_rat (N : Fin n → List (Fin n)) (s t : Finset (Fin n)) :
    Pivot.over ℚ (integerCut N s t) = cut (host N) s t := by
  ext x y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> by_cases he : y ∈ N x <;>
    simp [Pivot.over,integerCut,cut,mask,host,Matrix.mul_diagonal,Matrix.diagonal_mul,hx,hy,he]

theorem integerCut_entry (K : Type) [CommRing K] (N : Fin n → List (Fin n))
    {s t : Finset (Fin n)} {x y : Fin n} (hx : x ∈ s) (hy : y ∈ t) :
    Pivot.over K (integerCut N s t) x y = edge K N x y := by
  by_cases he : y ∈ N x <;> simp [Pivot.over,integerCut,edge,hx,hy,he]

theorem field_low [Fact q.Prime] (I : Type) (hq : q ≤ 2^b) (N : Fin n → List (Fin n))
    (s t : Finset (Fin n)) :
    Low s t (fun _ => 4*b+1) (rank N s t) (edge (RingAt I q) N) := by
  let A := Pivot.over (ZMod q) (integerCut N s t)
  let L := (univ : Finset (Fin n)).toList
  obtain ⟨hl,he⟩ := fieldScan_spec L (by simp [L]) L A (by simp [L])
  have hr := Pivot.reduction_le (integerCut N s t) q
  rw [integerCut_rat] at hr
  refine ⟨mapStrip (liftField I q) (fieldScan L L A),?_,?_,?_⟩
  · rw [mapStrip,List.length_map]
    exact hl.trans hr
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨fun x _ => constant ∅ hq (u.1 x),fun y _ => constant ∅ hq (u.2 y)⟩
  · intro x hx y hy
    rw [map_entry,he x y]
    unfold A
    rw [integerCut_entry (ZMod q) N hx hy]
    simp [edge,apply_ite (liftField I q)]

end DyadicRank.StoredFast
