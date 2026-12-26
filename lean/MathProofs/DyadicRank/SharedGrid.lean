import MathProofs.DyadicRank.SharedSquare

/-! A materialized blocked product. Build every triple of tiles before
reading lanes. The last accumulator write stores a finished output word. -/
noncomputable section
namespace DyadicRank.Shared
open Matrix MomentGrid
open SevenWords (words)
open TileGrid (count)

variable {I D J : Type} [Fintype I] [Fintype D] [Fintype J] {q d : ℕ}

abbrev Blocks (I : Type) [Fintype I] (d : ℕ) := Fin (count (Fintype.card I) d)

/-- Two gathers with a read and a write each. The crop is included
in the square call. One add per lane reserves three more transfers. -/
def tiles (E : Engine) (B t : ℕ) (hd : 0 < d) (A : I → D → ZMod q) (C : D → J → ZMod q) :=
  batch fun a : Blocks I d =>
    batch fun k : Blocks D d =>
      batch fun c : Blocks J d =>
        let x := hold (words (piece hd A a k))
        let y := hold (words (piece hd C k c))
        let z := E d x y
        (z.1,z.2+d^2*(2*(B+1)+7*t))

def gridCost (B t d x k y : ℕ) := columns B d x k y + gridMoves d x k y * t

theorem tiles_eq (S B t : ℕ) (hd : 0 < d) (A : I → D → ZMod q) (C : D → J → ZMod q) :
    tiles (prepare S B q t) B t hd A C =
      ((fun a k c => MomentGrid.square S B q (words (piece hd A a k)) (words (piece hd C k c))),
        gridCost B t d (Fintype.card I) (Fintype.card D) (Fintype.card J)) := by
  simp only [tiles,hold_eq,prepare_eq,batch_eq]
  apply Prod.ext
  · rfl
  · dsimp only [gridCost,columns,gridMoves,cropCost,squareCost]
    ring

def blocked (E : Engine) (B t d : ℕ) (A : I → D → ZMod q) (C : D → J → ZMod q) :
    (I → J → ZMod q) × ℕ :=
  if hd : 0 < d then
    let z := tiles E B t hd A C
    let out := hold (of fun (i : I) (j : J) =>
      let x := slot hd i
      let y := slot hd j
      (WordSieve.collect B q (List.ofFn fun k : Blocks D d =>
        (z.1 x.1 k y.1 x.2 y.2,0))).1)
    (fun i j => (out i j : ZMod q),z.2)
  else (fun _ _ => 0,0)

theorem blocked_eq (S B t d : ℕ) (A : I → D → ZMod q) (C : D → J → ZMod q) :
    blocked (prepare S B q t) B t d A C =
      (MomentGrid.product S B d A C,gridCost B t d (Fintype.card I) (Fintype.card D)
        (Fintype.card J)) := by
  by_cases h : 0 < d
  · apply Prod.ext
    · funext i j
      simp only [blocked,dite_eq_left h,tiles_eq,hold_eq,of_apply,MomentGrid.product,laneSum]
    · simp only [blocked,dite_eq_left h,tiles_eq]
  · rw [show d = 0 by omega]
    apply Prod.ext
    · funext i j
      simp [blocked,MomentGrid.product]
    · simp [blocked,gridCost,columns,gridMoves,count]

end DyadicRank.Shared
