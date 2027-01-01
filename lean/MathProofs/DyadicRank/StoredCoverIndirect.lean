import MathProofs.DyadicRank.StoredCoverGeometry

/-! Absent direct arcs need no endpoint collision tests.
In particular an unoccupied cell vanishes at positive arity. -/
namespace DyadicRank.StoredCover
open Finset Tape.Formula
open Route (Input)
open MomentTwin (Maps)
open StoredJet (Site)
open StoredQuot (weight extend piece piece_value row_value empty_middle)
variable {n p : ℕ} {N : Input n} {C : Maps n} {R : Type} [CommRing R] {i j : Fin n}

theorem separate_cell (h : C.Valid (loops N)) (hd : j ∉ loops N i) (v : Site n p → R) :
    cell N C v i j =
      weight v false C.left i * weight v true C.right j * StoredQuot.middle v (common (loops N) i j) := by
  unfold cell weight
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hne,he⟩ := outside h hd (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rewrite [← StoredJet.pair,StoredJet.ends,ite_eq_left hne,he]
  rfl

theorem indirect_value (h : C.Valid (loops N)) (hd : j ∉ loops N i) (v : Site n p → R)
    {l : List (Fin n)} (hl : l.Nodup) (he : l.toFinset = common (loops N) i j) :
    value (extend C v) (piece (.inr (false,i)) (.inr (true,j)) l) = cell N C v i j := by
  rw [separate_cell h hd,piece_value C v _ _ hl he]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (row_value v false C.left i)
    (row_value v true C.right j)) rfl

theorem absent (h : C.Valid (loops N)) (he : common (loops N) i j = ∅)
    (hp : 0 < p) (v : Site n p → R) : cell N C v i j = 0 := by
  have hd : j ∉ loops N i := by
    intro hj
    have hi := (mem_common (loops N) i j i).mpr ⟨reflexive N i,hj⟩
    rw [he] at hi
    exact notMem_empty _ hi
  rw [separate_cell h hd,he,empty_middle hp,mul_zero]

end DyadicRank.StoredCover
