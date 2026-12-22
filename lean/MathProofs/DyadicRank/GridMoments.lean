import MathProofs.DyadicRank.Rank48
import MathProofs.DyadicRank.Moments

/-! Assemble weighted moment matrices and contract their grid readbacks. -/
noncomputable section
namespace DyadicRank.GridMoments
open Matrix SevenWords TileGrid Hier
variable {p b : ℕ} [Fact p.Prime]
variable {I J D V : Type} [Fintype I] [Fintype J] [Fintype D]

def product (b : ℕ) (A : Matrix I D (ZMod p)) (B : Matrix D J (ZMod p))
    (i : I) (j : J) : ZMod p :=
  let u := Fintype.equivFin I
  let v := Fintype.equivFin J
  let w := Fintype.equivFin D
  let X := A.submatrix u.symm w.symm
  let Y := B.submatrix w.symm v.symm
  let Z : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card J)) (ZMod p) := 0
  if hd : 0 < Fintype.card D then
    (tile (Nat.zero_lt_of_lt (u i).isLt) (Nat.zero_lt_of_lt (v j).isLt) b p
      (Rank48.square b p (Rank48.tables p)) (words X) (words Y) (words Z)
      (block hd (u i)) (block hd (v j)) (lane hd (u i)) (lane hd (v j)) : ℕ)
  else 0

theorem product_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0)
    (A : Matrix I D (ZMod p)) (B : Matrix D J (ZMod p)) (i : I) (j : J) :
    product b A B i j = (A*B) i j := by
  unfold product
  dsimp only
  split
  next hd =>
    rw [Rank48.read _ _ _ _ _ hp hn hd, ZMod.natCast_zmod_val, add_zero,
      ← Matrix.submatrix_mul _ _ _ _ _ (Equiv.bijective _)]
    simp
  next hd =>
    have : IsEmpty D := Fintype.card_eq_zero_iff.mp (by omega)
    simp [mul_apply]

def weighted (b : ℕ) (s : Finset V) (u : V → ZMod p) (F : V → I → ZMod p)
    (G : V → J → ZMod p) :=
  product b (of fun i (x : s) => u x * F x i) (of fun (x : s) j => G x j)

theorem weighted_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0)
    (s : Finset V) (u : V → ZMod p) (F : V → I → ZMod p) (G : V → J → ZMod p)
    (i : I) (j : J) : weighted b s u F G i j = moment s u F G i j := by
  rw [weighted,product_ok hp hn,mul_apply,moment]
  exact Finset.sum_attach s (fun x => u x * F x i * G x j)

def paired (b : ℕ) (a c : Rect V (ZMod p)) (s t : Finset V) (u v : V → ZMod p) :=
  ∑ i, ∑ j, weighted b s u (first a) (first c) i j * weighted b t v (second a) (second c) i j

theorem paired_ok (hp : p ≤ 2^b) (hn : (16:ZMod p) ≠ 0)
    (a c : Rect V (ZMod p)) (s t : Finset V) (u v : V → ZMod p) :
    paired b a c s t u v = ∑ x ∈ s, ∑ y ∈ t, u x * v y * point (a ++ c) x y := by
  simp only [paired,weighted_ok hp hn,← pair_eq,pair]

end DyadicRank.GridMoments
