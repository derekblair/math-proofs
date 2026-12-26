import MathProofs.DyadicRank.MomentVisit

/-! Logical reads and writes for a shared arithmetic schedule. Addresses
have a supplied width. Padding and submatrix views are wiring. -/
namespace DyadicRank.MomentGrid

/-- Two reads and a write for a scalar product. A term of a linear
combination costs a product and an addition, including coefficient,
temporary and partial sum accesses. -/
def moves : ℕ → ℕ
  | 0 => 3
  | m+1 => 48*moves m + (2*48*16+16*48)*(4^m)^2*6

theorem moves_le (B m : ℕ) (hb : 1 ≤ B) :
    moves m * (B+1) ≤ 3 * Rank48.budget B m := by
  induction m with
  | zero =>
    rw [moves,Rank48.budget,Bits.productCost]
    have h := Nat.mul_le_mul_left (4*(B+1)) hb
    omega
  | succ m ih =>
    rw [moves,Rank48.budget,add_mul,mul_assoc 48,mul_assoc _ 6]
    have hp : 6*(B+1) ≤ 3*SevenWords.price B := by unfold SevenWords.price; omega
    have ht := Nat.mul_le_mul_left ((2*48*16+16*48)*(4^m)^2) hp
    linarith only [ih,ht]

/-- Gather two words into each pair of input lanes, read and write
the cropped result (or its low bit), then add to the output tile. -/
def gridMoves (d x k y : ℕ) :=
  TileGrid.count x d * TileGrid.count k d * TileGrid.count y d *
    (moves (Nat.clog 4 d) + d^2*(2*2+2+3))

theorem gridMoves_le (B d x k y : ℕ) (hb : 1 ≤ B) :
    gridMoves d x k y * (B+1) ≤ 5 * columns B d x k y := by
  unfold gridMoves columns
  rw [mul_assoc (_ * _ * _),← mul_assoc 5,mul_comm 5,mul_assoc _ 5]
  apply Nat.mul_le_mul_left
  rw [add_mul]
  have h := moves_le B (Nat.clog 4 d) hb
  linarith only [h,Nat.zero_le (Rank48.budget B (Nat.clog 4 d)),Nat.zero_le (d^2*(B+1))]

/-- One address per transfer, rounded up to whole groups of B+1 bits. -/
def bus (B α : ℕ) := 1 + (α+B)/(B+1)

def factor (B α : ℕ) := 1 + 5*bus B α

theorem traffic_le (B α c t : ℕ) (ht : t*(B+1) ≤ 5*c) :
    c + t*(B+α+1) ≤ c*factor B α := by
  have h : α ≤ (α+B)/(B+1)*(B+1) := by
    have hm : (α+B) % (B+1) ≤ B := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos B))
    have he := Nat.div_add_mod (α+B) (B+1)
    rw [Nat.mul_comm] at he
    exact Nat.le_of_add_le_add_right (he.symm.le.trans (Nat.add_le_add_left hm _))
  have he : B+α+1 ≤ (B+1)*bus B α := by
    rw [bus,mul_add,mul_one,mul_comm (B+1) (_ / _)]
    omega
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left t he) c).trans ?_
  rw [← mul_assoc t]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) c).trans_eq (by unfold factor; ring)

theorem scalarMoves_le (B k : ℕ) :
    (3*k)*(B+1) ≤ 5*(k*Hier.opColumns B) := by
  unfold Hier.opColumns
  have h := Nat.le_mul_of_pos_right (k*(B+1)) (show 0 < 2*B+1 by omega)
  linarith only [h,Nat.zero_le (k*(B+1))]

/-- The same normalization works for every concatenation of schedules. -/
theorem addMoves {B a b x y : ℕ} (ha : x*(B+1) ≤ 5*a) (hb : y*(B+1) ≤ 5*b) :
    (x+y)*(B+1) ≤ 5*(a+b) := by
  rw [add_mul,mul_add 5]
  exact Nat.add_le_add ha hb

noncomputable section
open Hier
variable {V I K : Type} {B q : ℕ}

private theorem stripMoves_le (hb : 1 ≤ B) (d x y : ℕ) (a : Rect V K) :
    (a.map fun z => gridMoves d x z.length y).sum * (B+1) ≤
      5*(a.map fun z => columns B d x z.length y).sum := by
  induction a with
  | nil => simp
  | cons z a ih =>
    simp only [List.map_cons,List.sum_cons]
    exact addMoves (gridMoves_le B d x z.length y hb) ih

def crossMoves (s t : Finset V) (u v : V → ZMod q) (a : Rect V (ZMod q)) :=
  let S := s.card+t.card
  let R := span a
  let k := a.length/2
  if a.length < 2 then 3*(blockT 1 u v a s t).ops
  else if S ≤ 1 then 0
  else if S < R^k then
    (a.map fun z => gridMoves (min S R) s.card z.length t.card).sum +
      3*((a.length+3)*S*S)
  else
    let X := Fintype.card (Index (a.take k))
    let Y := Fintype.card (Index (a.drop k))
    gridMoves (R^k) X s.card Y + gridMoves (R^k) X t.card Y +
      3*((a.length+1)*S*(X+Y)+2*X*Y)

theorem crossMoves_le (n : ℕ) (hb : 1 ≤ B) (s t : Finset V) (u v : V → ZMod q)
    (a : Rect V (ZMod q)) :
    crossMoves s t u v a * (B+1) ≤ 5*(cross n B s t u v a).2 := by
  have he : (a.take (a.length/2)).length + (a.drop (a.length/2)).length = a.length := by
    rw [← List.length_append,List.take_append_drop]
  dsimp only [crossMoves,cross]
  split_ifs
  · exact scalarMoves_le _ _
  · simp
  · exact addMoves (stripMoves_le hb _ _ _ a) (scalarMoves_le _ _)
  · simp only [pairFee,he]
    exact addMoves (addMoves (gridMoves_le _ _ _ _ _ hb) (gridMoves_le _ _ _ _ _ hb))
      (scalarMoves_le _ _)

variable [DecidableEq V]

def visitMoves (diag : Bool) (ks : List I) (u v : V → ZMod q) :
    (d : ℕ) → List V → (I → Store V (ZMod q) d) → ℕ
  | 0, vs, a => 3*(leafT diag ks u v (fun i x y => a i x y) vs.toFinset).ops
  | d+1, vs, a =>
    if vs.length = 0 then 0 else
    let l := left vs
    let r := right vs
    visitMoves diag ks u v d l (fun i => (a i).ll) +
    visitMoves diag ks u v d r (fun i => (a i).rr) +
    crossMoves l.toFinset r.toFinset u v (ks.map fun i => (a i).lr) +
    crossMoves r.toFinset l.toFinset u v (ks.map fun i => (a i).rl) + 3*3

theorem visitMoves_le (n : ℕ) (hb : 1 ≤ B) (diag : Bool) (ks : List I) (u v : V → ZMod q)
    (d : ℕ) (vs : List V) (a : I → Store V (ZMod q) d) :
    visitMoves diag ks u v d vs a * (B+1) ≤ 5*(visit n B diag ks u v d vs a).2 := by
  induction d generalizing vs with
  | zero => exact scalarMoves_le _ _
  | succ d ih =>
    rw [visitMoves,visit]
    split_ifs
    · simp
    · exact addMoves (addMoves (addMoves (addMoves
        (ih (left vs) (fun i => (a i).ll)) (ih (right vs) (fun i => (a i).rr)))
        (crossMoves_le n hb _ _ u v (ks.map fun i => (a i).lr)))
        (crossMoves_le n hb _ _ u v (ks.map fun i => (a i).rl))) (scalarMoves_le B 3)

end
end DyadicRank.MomentGrid
