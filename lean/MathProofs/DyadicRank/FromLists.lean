import MathProofs.DyadicRank.Projection
import MathProofs.DyadicRank.ProductCost
import Mathlib.Algebra.BigOperators.Field

/-! From raw, possibly repeated neighbor entries to both directed sibling
blocks and their stored product. The row tree uses only rows of this cut. -/
noncomputable section
namespace DyadicRank.Sparse
open Finset Matrix Hier

variable {V : Type} [DecidableEq V] [Fintype V]

def listing (s : Finset V) : Order s :=
  ⟨univ.toList, nodup_toList _, toList_toFinset _⟩

omit [Fintype V] in
theorem listing_depth (s : Finset V) : depth (listing s) = Nat.clog 2 s.card := by
  simp [depth, listing]

def support (N : V → List V) (s t : Finset V) (i : s) := (N i.val).toFinset ∩ t

def host (N : V → List V) : Mat V :=
  Matrix.of fun i j => if j ∈ N i then 1 else 0

theorem rows_eq (N : V → List V) (s t : Finset V) :
    data (support N s t) = Pivot.rows (cut (host N) s t) s := by
  ext i j
  by_cases ht : j ∈ t <;> by_cases hn : j ∈ N i.val <;>
    simp [data, Pivot.over, binary, support, Pivot.rows, cut, mask, host,
      Matrix.mul_diagonal, Matrix.diagonal_mul, i.property, ht, hn]

def edge (K : Type) [CommRing K] (N : V → List V) (i j : V) : K :=
  if j ∈ N i then 1 else 0

def denominator (N : V → List V) (s t : Finset V) : ℤ :=
  let R := support N s t
  (gram R (plan R (listing s)).ids).det

def asStrip (K : Type) [Field K] (N : V → List V) (s t : Finset V) : Strip V K :=
  let R := support N s t
  let u := (plan R (listing s)).ids
  (univ : Finset u).toList.map fun i =>
    (fun x => if h : x ∈ s then (table R u ⟨x,h⟩ i : K) / (gram R u).det else 0,
     fun y => (binary R i.val y : K))

abbrev strip (N : V → List V) (s t : Finset V) := asStrip ℚ N s t

theorem strip_size (K : Type) [Field K] (N : V → List V) (s t : Finset V) :
    (asStrip K N s t).length ≤ (cut (host N) s t).rank := by
  simp only [asStrip, List.length_map, length_toList, card_univ, Fintype.card_coe]
  rw [(factor (support N s t) (listing s)).1, rows_eq]
  exact rank_submatrix_le _ _ _

theorem asStrip_ok (K : Type) [Field K] (N : V → List V) (s t : Finset V)
    (hd : (denominator N s t : K) ≠ 0) (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ t) :
    entry (asStrip K N s t) x y = edge K N x y := by
  let R := support N s t
  let u := (plan R (listing s)).ids
  let i : s := ⟨x,hx⟩
  obtain ⟨_,_,he⟩ := factor R (listing s)
  change ((gram R u).det : K) ≠ 0 at hd
  have hh := congrArg (fun M : Matrix s V ℤ => (M i y : K)) he
  change ((table R u * Pivot.rows (binary R) u) i y : K) =
    (((gram R u).det • binary R) i y : K) at hh
  simp only [Matrix.mul_apply, Pivot.rows, submatrix_apply, id_eq, Matrix.smul_apply,
    smul_eq_mul, Int.cast_mul, Int.cast_sum] at hh
  have hz : (binary R i y : K) = edge K N x y := by
    by_cases h : y ∈ N x <;> simp [R, i, binary, edge, support, hy, h]
  simp only [entry, asStrip, List.map_map, Function.comp_apply, dite_eq_left hx, sum_map_toList]
  change (∑ j : u, ((table R u i j : K) / (gram R u).det) * (binary R j.val y : K)) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← sum_div, hh, mul_div_cancel_left₀ _ hd, hz]

theorem strip_ok (N : V → List V) (s t : Finset V) (x : V) (hx : x ∈ s) (y : V) (hy : y ∈ t) :
    entry (strip N s t) x y = host N x y := by
  have hn : denominator N s t ≠ 0 := plan_det _ _
  exact asStrip_ok ℚ N s t (by exact_mod_cast hn) x hx y hy

def buildOver (K : Type) [Field K] (N : V → List V) : (d : ℕ) → List V → Store V K d
  | 0, _ => fun x y => edge K N x y
  | d+1, vs =>
    let l := left vs
    let r := right vs
    ⟨buildOver K N d l, buildOver K N d r, asStrip K N l.toFinset r.toFinset, asStrip K N r.toFinset l.toFinset⟩

abbrev build (N : V → List V) (d : ℕ) (vs : List V) := buildOver ℚ N d vs

theorem build_ok (N : V → List V) (d : ℕ) (vs : List V) :
    Holds (host N) d vs (build N d vs) := by
  induction d generalizing vs with
  | zero => exact fun _ _ _ _ => rfl
  | succ d ih => exact ⟨ih _, ih _, strip_ok _ _ _, strip_ok _ _ _⟩

private theorem small (M : Mat V) (r d : ℕ) {vs : List V} (hs : vs.length ≤ 1) :
    bounded M r d vs := by
  cases d with
  | zero => trivial
  | succ => exact fun h => (not_lt_of_ge hs h).elim

theorem split_bounds {M : Mat V} {r d : ℕ} {vs : List V}
    (h : bounded M r (d+1) vs) :
    (cut M (left vs).toFinset (right vs).toFinset).rank ≤ r ∧
    (cut M (right vs).toFinset (left vs).toFinset).rank ≤ r ∧
    bounded M r d (left vs) ∧ bounded M r d (right vs) := by
  by_cases hs : 1 < vs.length
  · exact h hs
  have e : left vs = [] := by simp [left, show vs.length / 2 = 0 by omega]
  refine ⟨?_, ?_, small _ _ _ ?_, small _ _ _ ?_⟩
  · simp [e, cut, mask]
  · simp [e, cut, mask]
  · simp [e]
  · simp only [right, List.length_drop]; omega

theorem over_fits (K : Type) [Field K] (N : V → List V) (r d : ℕ) (vs : List V)
    (h : bounded (host N) r d vs) : Fits r d (buildOver K N d vs) := by
  induction d generalizing vs with
  | zero => trivial
  | succ d ih =>
    simp only [buildOver, Fits]
    obtain ⟨hx,hy,hl,hr⟩ := split_bounds h
    exact ⟨(strip_size K _ _ _).trans hx, (strip_size K _ _ _).trans hy, ih _ hl, ih _ hr⟩

theorem build_fits (N : V → List V) (r d : ℕ) (vs : List V)
    (h : bounded (host N) r d vs) : Fits r d (build N d vs) := over_fits ℚ N r d vs h

/-- No hierarchy or basis is an input. The scalar-operation bound is for
the product phase. The charge for constructing each cut is separate. -/
theorem raw_product (o : Order V) (N M : V → List V) (r : ℕ)
    (hn : bounded (host N) r (depth o) o.vertices)
    (hm : bounded (host M) r (depth o) o.vertices) :
    let d := depth o
    let a := build N d o.vertices
    let b := build M d o.vertices
    Holds (host N * host M) d o.vertices (product d o.vertices a b) ∧
    Fits ((d+1)*r) d (product d o.vertices a b) ∧
    mulCost d o.vertices a b ≤ o.vertices.length * productRate d r :=
  build_product o (host N) (host M) r _ _ (build_ok _ _ _) (build_ok _ _ _)
    (build_fits _ _ _ _ hn) (build_fits _ _ _ _ hm)

end DyadicRank.Sparse
