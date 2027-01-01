import MathProofs.DyadicRank.ArenaCost
import Mathlib.Algebra.BigOperators.Fin

/-! Finite matrix storage. The index equivalence is chosen once per
shape. Each slot has a fixed bit width, including on empty rectangles.
The intermediate query result array carries two accounting counters. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Finset
variable {I J : Type} [Fintype I] [Fintype J]

def index (I J : Type) [Fintype I] [Fintype J] :=
  (Equiv.prodCongr (Fintype.equivFin I) (Fintype.equivFin J)).trans finProdFinEquiv

abbrev Words (b : ℕ) := Array (Word b)

def matrix (I J : Type) [Fintype I] [Fintype J] {b : ℕ} (a : Words b) : Matrix I J ℤ :=
  Matrix.of fun i j => ((a[((index I J) (i,j)).val]?.getD (narrow b 0)).val : ℤ)

def fetch (f : I → J → Arena.Sum) :=
  Array.ofFn (fun k => Function.uncurry f ((index I J).symm k))

def encode (b : ℕ) (a : Array Arena.Sum) := a.map fun z => narrow b z.value

def total (g : Arena.Sum → ℕ) (a : Array Arena.Sum) := (a.toList.map g).sum

theorem fetch_size (f : I → J → Arena.Sum) (b : ℕ) :
    (encode b (fetch f)).size = Fintype.card I * Fintype.card J := by
  simp [encode,fetch]

theorem matrix_eq (f : I → J → Arena.Sum) (b : ℕ) (h : ∀ i j, (f i j).value < 2^b) :
    matrix I J (encode b (fetch f)) = Matrix.of fun i j => ((f i j).value : ℤ) := by
  ext i j
  let k := index I J (i,j)
  have he : k.val < (encode b (fetch f)).size := by rw [fetch_size]; exact k.isLt
  unfold k at he
  simp only [matrix,Matrix.of_apply,Array.getElem?_eq_getElem he,Option.getD_some]
  simp only [encode,Array.getElem_map,fetch,Array.getElem_ofFn]
  simp only [Fin.eta,Equiv.symm_apply_apply,Function.uncurry_apply_pair,narrow_ok _ _ (h _ _)]

theorem total_eq (f : I → J → Arena.Sum) (g : Arena.Sum → ℕ) :
    total g (fetch f) = ∑ i, ∑ j, g (f i j) := by
  simp only [total,fetch,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn]
  rw [← Fintype.sum_prod_type' (fun i j => g (f i j))]
  exact Equiv.sum_comp (index I J).symm (fun p => g (f p.1 p.2))

end DyadicRank.Cache
