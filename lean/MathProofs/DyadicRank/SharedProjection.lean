import MathProofs.DyadicRank.SharedInverse
import MathProofs.DyadicRank.SharedGrid

/-! Share one reduced rectangle between a cropped inverse and a grid.
The scalar reductions are paid by the per-count term of the opening.
The charge returned here is for the inverse and grid only. -/
noncomputable section
namespace DyadicRank.Shared
open Matrix Cache.Slots.Deferred.Direct

variable {I : Type} {S B q a : ℕ}

def solve (E : Engine) (B q t : ℕ) (e : Fin a ≃ I) (M : Matrix I I ℕ) :=
  let m := Original.depth a a
  let u := inverse E B q t m (Original.fill (2^m) (M.submatrix e e))
  let x := u.1.submatrix (Original.jdx a a) (Original.idx a a)
  (x.submatrix e.symm e.symm,u.2)

theorem solve_eq (B q t : ℕ) (hs : 2^Nat.clog 2 a ≤ S) (e : Fin a ≃ I)
    (M : Matrix I I ℕ) :
    solve (prepare S B q t) B q t e M = (invert S B q e M,inverseCost B t (Nat.clog 2 a)) := by
  -- Keep the dependent crop indices at the padding depth until the result is cropped.
  have hd : Original.depth a a = Nat.clog 2 a := by rw [Original.depth,max_self]
  have h : 2^Original.depth a a ≤ S := hd.symm ▸ hs
  rw [← hd]
  dsimp only [solve,invert,cropped]
  rw [inverse_eq B q t h]

variable [Fintype I] [DecidableEq I]

def projectBlock (E : Engine) (B q t k : ℕ) (s : Finset I) (M : Matrix I s ℤ) :=
  let C := hold (of fun (i : I) (j : s) => (Bits.reduce B q k (M i j)).1)
  let G := C.submatrix (fun i : s => i.val) id
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let u := solve E B q t e G
  let z := blocked E B t s.card (fun i j => (C i j : ZMod q)) (fun i j => (u.1 i j : ZMod q))
  (z.1,u.2+z.2)

def projectCost (B t x s : ℕ) :=
  inverseCost B t (Nat.clog 2 s) + gridCost B t s x s s

theorem projectBlock_eq [Fact q.Prime] (B t k : ℕ) (s : Finset I) (M : Matrix I s ℤ)
    (hs : 2^Nat.clog 2 s.card ≤ S) :
    projectBlock (prepare S B q t) B q t k s M =
      (project S B q k s M,projectCost B t (Fintype.card I) s.card) := by
  simp only [projectBlock,hold_eq,solve_eq B q t hs,blocked_eq,Fintype.card_coe,
    project,Bits.blockWords,projectCost]

theorem project_balance (B α x s : ℕ) :
    projectCost B (B+α+1) x s + spare B (B+α+1) (Nat.clog 2 s) = calculation B α x s := by
  rw [projectCost,add_right_comm,inverse_balance]
  unfold gridCost calculation arithmetic operands
  ring

theorem project_rows (B α x s r : ℕ) (hb : 1 ≤ B) (hx : s ≤ x) (hr : s ≤ r) :
    projectCost B (B+α+1) x s ≤ fixedWork B α + x*(rowWork B r * MomentGrid.factor B α) :=
  (Nat.le_add_right _ _).trans ((project_balance B α x s).trans_le
    (calculation_rows B α x s r hb hx hr))

end DyadicRank.Shared
