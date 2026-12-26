import MathProofs.DyadicRank.SquareLine

/-! Each residual appends three full squares. Each join appends seven.
Products use the same cropped driver as the rectangular grid. Reindexing
a saved square changes only its reader. -/
noncomputable section
namespace DyadicRank.Shared.Ram
open Matrix SevenProduct

theorem Line.Sound.agree {I : Type} {d : ℕ} {p : Line I d} {f k : I → Sq ℕ d × ℕ}
    (hp : p.Sound f) (he : ∀ i, f i = k i) : p.Sound k := by
  rw [← funext he]
  exact hp

namespace Pivot

abbrev Quad (m : ℕ) := Block ℕ (2^m)
abbrev Pair (m : ℕ) := Quad m × Quad m
abbrev Triple (m : ℕ) := Pair m × Quad m

def flat (m : ℕ) (A : Quad m) := A.submatrix (halves m).symm (halves m).symm
def parts (m : ℕ) (A : Sq ℕ (2^(m+1))) := A.submatrix (halves m) (halves m)

theorem parts_flat (m : ℕ) (A : Quad m) : parts m (flat m A) = A := by
  ext i j
  simp [parts,flat]

def result (m : ℕ) (u : Quad m × ℕ) := (flat m u.1,u.2)

def reduceBlock (K : Driver) (B q t m : ℕ) : Line (Pair m) (2^(m+1)) :=
  let mul := Line.product K (fun p : Pair m => flat m p.1) (fun p => flat m p.2)
  let sub := Line.point (fun p : Pair m => flat m (Quadrants.diff B q m p.1 p.2))
    (combineCost B t (2^(m+1)))
  mul.link (fun p u => (parts m u,p.1))
    (mul.link (fun p v => (p.2,parts m v)) sub)

theorem reduceBlock_sound (S B q t m : ℕ) :
    (reduceBlock (driver S B q t) B q t m).Sound
      (fun p => result m (residual (prepare S B q t) B q t m p.1 p.2)) := by
  unfold reduceBlock
  refine Line.Sound.agree (Line.Sound.link (Line.product_sound S B q t _ _) _
    (Line.Sound.link (Line.product_sound S B q t _ _) _ (Line.point_sound _ _))) ?_
  intro p
  simp only [Line.feed,result,residual,hold_eq,blockMul,flat,parts,add_assoc]

/-- For the join, form 1-XA and 1-AX in distinct pairs of slots. -/
def complement (K : Driver) (B q t m : ℕ) : Line (Pair m) (2^(m+1)) :=
  let mul := Line.product K (fun p : Pair m => flat m p.1) (fun p => flat m p.2)
  mul.link (fun _ u => parts m u)
    (Line.point (fun X => flat m (Quadrants.diff B q m 1 X)) (combineCost B t (2^(m+1))))

def complementValue (E : Engine) (B q t m : ℕ) (p : Pair m) :=
  let u := blockMul E m p.1 p.2
  (flat m (Quadrants.diff B q m 1 u.1),u.2 + combineCost B t (2^(m+1)))

theorem complement_sound (S B q t m : ℕ) :
    (complement (driver S B q t) B q t m).Sound
      (complementValue (prepare S B q t) B q t m) := by
  unfold complement
  exact Line.Sound.link (Line.product_sound S B q t _ _) _ (Line.point_sound _ _)

/-- Input ((A,X),Y). After the complements the live views are
((X,Y),L,R). The last three writes are LY, (LY)R and X+(LY)R. -/
def joinBlock (K : Driver) (B q t m : ℕ) : Line (Triple m) (2^(m+1)) :=
  let comp := complement K B q t m
  let left := comp.pre (fun p : Triple m => (p.1.2,p.1.1))
  let right := comp.pre (fun p : Triple m × Quad m => p.1.1)
  let first := Line.product K (fun p : Pair m × Pair m => flat m p.2.1)
    (fun p => flat m p.1.2)
  let last := Line.product K (fun p : Triple m => flat m p.1.2) (fun p => flat m p.2)
  let add := Line.point (fun p : Pair m => flat m (Quadrants.plus B q m p.1 p.2))
    (combineCost B t (2^(m+1)))
  left.link (fun p u => (p,parts m u))
    (right.link (fun p v => ((p.1.1.2,p.1.2),(p.2,parts m v)))
      (first.link (fun p w => ((p.1.1,parts m w),p.2.2))
        (last.link (fun p z => (p.1.1,parts m z)) add)))

set_option maxHeartbeats 800000 in
theorem joinBlock_sound (S B q t m : ℕ) :
    (joinBlock (driver S B q t) B q t m).Sound
      (fun p => result m (merge (prepare S B q t) B q t m p.1.1 p.1.2 p.2)) := by
  unfold joinBlock
  have hc := complement_sound S B q t m
  refine Line.Sound.agree (Line.Sound.link (hc.pre _) _
    (Line.Sound.link (hc.pre _) _
      (Line.Sound.link (Line.product_sound S B q t _ _) _
        (Line.Sound.link (Line.product_sound S B q t _ _) _ (Line.point_sound _ _))))) ?_
  intro p
  simp only [Line.feed,complementValue,result,merge,hold_eq,parts_flat]
  exact Prod.ext rfl (by dsimp only [blockMul,flat,parts]; omega)

end Pivot
end DyadicRank.Shared.Ram
