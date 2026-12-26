import MathProofs.DyadicRank.WordRank
import MathProofs.DyadicRank.Tiles

/-! A product with accumulation in canonical residue words, including
empty and partial panels. This realizes the classical cubic exponent
for arithmetic columns. -/
noncomputable section
namespace DyadicRank.Bits
open Matrix Finset
variable {I J K : Type} {p : ℕ} [Fact p.Prime]

def macCost (b : ℕ) := productCost b + 2*(b+1)

def dotAdd (b p c : ℕ) (u v : J → ℕ) : List J → ℕ × ℕ
  | [] => (c,0)
  | j :: js =>
    let t := dotAdd b p c u v js
    let a := times b p (u j) b (v j)
    let r := plus b p a.1 t.1
    (r.1, a.2+r.2+t.2)

theorem dotAdd_spec (b : ℕ) (hp : p ≤ 2^b) (c : ZMod p) (u v : J → ZMod p) (js : List J) :
    dotAdd b p c.val (fun j => (u j).val) (fun j => (v j).val) js =
      ((((js.map (fun j => u j * v j)).sum + c)).val, js.length * macCost b) := by
  induction js with
  | nil => simp [dotAdd]
  | cons j js ih =>
    simp only [dotAdd, ih, times_spec b hp, plus_spec b hp, List.map_cons, List.sum_cons,
      List.length_cons, Nat.succ_mul, add_assoc, macCost, productCost]
    congr 1
    ring

variable [Fintype I] [Fintype J] [Fintype K]

def multiplyAdd (b p : ℕ) (A : Matrix I J ℕ) (B : Matrix J K ℕ) (C : Matrix I K ℕ) :=
  let t := fun i k => dotAdd b p (C i k) (A i) (fun j => B j k) univ.toList
  (Matrix.of fun i k => (t i k).1, ∑ i, ∑ k, (t i k).2)

theorem multiplyAdd_spec (b : ℕ) (hp : p ≤ 2^b) (A : Matrix I J (ZMod p))
    (B : Matrix J K (ZMod p)) (C : Matrix I K (ZMod p)) :
    multiplyAdd b p (words A) (words B) (words C) =
      (words (A*B+C), Fintype.card I * (Fintype.card K * (Fintype.card J * macCost b))) := by
  have h (i : I) (k : K) : dotAdd b p (words C i k) (words A i)
      (fun j => words B j k) univ.toList =
        (((A*B+C) i k).val, Fintype.card J * macCost b) := by
    rw [Matrix.add_apply, Matrix.mul_apply, ← card_univ, ← length_toList, ← sum_map_toList]
    exact dotAdd_spec b hp _ (A i) (fun j => B j k) _
  simp only [multiplyAdd, h, sum_const, card_univ, smul_eq_mul]
  rfl

theorem tile_cubic (b d : ℕ) (hp : p ≤ 2^b) (A : Matrix I J (ZMod p))
    (B : Matrix J K (ZMod p)) (C : Matrix I K (ZMod p))
    (hi : Fintype.card I ≤ d) (hj : Fintype.card J ≤ d) (hk : Fintype.card K ≤ d) :
    (multiplyAdd b p (words A) (words B) (words C)).2 ≤ d^3 * macCost b := by
  rw [multiplyAdd_spec b hp]
  dsimp only
  calc
    _ ≤ d * (d * (d * macCost b)) := by gcongr
    _ = _ := by ring

end DyadicRank.Bits
