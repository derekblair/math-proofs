import MathProofs.DyadicRank.StoredPivotFactor
import MathProofs.DyadicRank.StoredFastField

/-! Use the modular support tree in the dual rectangle argument.
A rank drop only shortens the emitted strip. -/
noncomputable section
namespace DyadicRank.StoredPivot
open Finset
open Hier (Strip entry mapStrip map_entry)
open StoredCut (Low RingAt rank liftField constant)
open Sparse (edge support)
variable {n b q : ℕ} [Fact q.Prime]

def strip (K : Type) [Field K] [DecidableEq K] (N : Fin n → List (Fin n))
    (s t : Finset (Fin n)) : Strip (Fin n) K :=
  let R := support N s t
  let u := (plan K R).ids
  let C := project K R u
  (order u).map fun i =>
    (fun x => if h : x ∈ s then C ⟨x,h⟩ i else 0,fun y => mat K R i.val y)

theorem modular_rank (N : Fin n → List (Fin n)) (s t : Finset (Fin n)) :
    (mat (ZMod q) (support N s t)).rank ≤ rank N s t := by
  let R := support N s t
  have he : mat (ZMod q) R = Pivot.over (ZMod q) (Sparse.binary R) := by
    ext x y
    by_cases h : y ∈ R x <;> simp [mat,Pivot.over,Sparse.binary,h]
  rw [he]
  refine (Pivot.reduction_le (Sparse.binary R) q).trans ?_
  change (Sparse.data (support N s t)).rank ≤ _
  rw [Sparse.rows_eq]
  exact Matrix.rank_submatrix_le _ _ _

theorem strip_spec (N : Fin n → List (Fin n)) (s t : Finset (Fin n)) :
    (strip (ZMod q) N s t).length ≤ rank N s t ∧
    ∀ x ∈ s, ∀ y ∈ t, entry (strip (ZMod q) N s t) x y = edge (ZMod q) N x y := by
  let R := support N s t
  let u := (plan (ZMod q) R).ids
  obtain ⟨hl,he⟩ := factor (ZMod q) R
  constructor
  · simp only [strip,List.length_map,order_length,Fintype.card_coe]
    exact hl.trans (modular_rank N s t)
  · intro x hx y hy
    let i : s := ⟨x,hx⟩
    have hv := congrArg (fun A : Matrix s (Fin n) (ZMod q) => A i y) he
    have hz : mat (ZMod q) R i y = edge (ZMod q) N x y := by
      simp [mat,R,i,support,edge,hy]
    simp only [entry,strip,List.map_map,Function.comp_def,dite_eq_left hx]
    rw [← List.sum_toFinset _ (show (order u).Nodup from sort_nodup _ _)]
    refine Eq.trans (Finset.sum_congr ?_ (fun _ _ => rfl)) (hv.trans hz)
    ext j
    simp [order]

theorem field_low (I : Type) (hq : q ≤ 2^b) (N : Fin n → List (Fin n))
    (s t : Finset (Fin n)) :
    Low s t (fun _ => 4*b+1) (rank N s t) (edge (RingAt I q) N) := by
  obtain ⟨hl,he⟩ := strip_spec (q := q) N s t
  refine ⟨mapStrip (liftField I q) (strip (ZMod q) N s t),?_,?_,?_⟩
  · rw [mapStrip,List.length_map]
    exact hl
  · intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨fun x _ => constant ∅ hq (u.1 x),fun y _ => constant ∅ hq (u.2 y)⟩
  · intro x hx y hy
    rw [map_entry,he x hx y hy]
    simp [edge,apply_ite (liftField I q)]

end DyadicRank.StoredPivot
