import MathProofs.TomarPencil.Sight

/-! A motion of a grid acts on its two post orders separately, with
the option of interchanging them. The three interchanges must come
from one star. -/
namespace TomarPencil.Tiles

/-- One of six orders, read in lexicographic order. -/
def permAux (n : ℕ) : Fin 3 → Fin 3 :=
  match n with
  | 0 => three 0 1 2
  | 1 => three 0 2 1
  | 2 => three 1 0 2
  | 3 => three 1 2 0
  | 4 => three 2 0 1
  | _ => three 2 1 0

def perm (n : ℕ) := permAux (n%6)

theorem perm_inj (n) : Function.Injective (perm n) := by
  have v : ∀ a : Fin 6, ∀ i j, permAux a.val i = permAux a.val j → i = j := by decide
  exact fun {i j} => v ⟨_,Nat.mod_lt n (by decide)⟩ i j

noncomputable def permEquiv (n : ℕ) : Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective (perm n) (Finite.injective_iff_bijective.mp (perm_inj n))

def toggle (k i : Fin 4) : Fin 4 := ⟨(k.val ^^^ i.val) % 4,Nat.mod_lt _ (by decide)⟩

theorem toggle_inv : ∀ k i, toggle k (toggle k i) = i := by decide +kernel

def byStar (k : Fin 4) : Fin 4 ≃ Fin 4 := ⟨toggle k,toggle k,toggle_inv k,toggle_inv k⟩

theorem toggle_side : ∀ k i p, facing (byStar k i) p = (facing i p ^^ facing k p) := by
  decide +kernel

def squareOf (a b : Fin 3) : Cell := ⟨3*a.val + b.val,by omega⟩

noncomputable def postMap (n : ℕ) (b : Bool) := if b then permEquiv (n/6) else permEquiv n

noncomputable def motion (n : ℕ) (b : Bool) (t : Cell) :=
  let i := postMap n false (row t)
  let j := postMap n true (col t)
  if b then squareOf j i else squareOf i j

theorem motion_axis (n b t c) :
    axisIndex (c ^^ b) (motion n b t) = postMap n c (axisIndex c t) := by
  have v : ∀ i j, row (squareOf i j) = i ∧ col (squareOf i j) = j := by decide
  cases b <;> cases c <;> simp [axisIndex,motion,(v _ _).1,(v _ _).2]

theorem motion_inj (n b) : Function.Injective (motion n b) := by
  intro i j e
  have v (c) := (postMap n c).injective
    ((motion_axis n b i c).symm.trans (by rw [e]; exact motion_axis n b j c))
  exact (show ∀ i j : Cell, row i = row j → col i = col j → i = j by decide) _ _
    (v false) (v true)

def readZero (n : ℕ) (z : Cell) : Cell :=
  ⟨(n >>> (4*z.val)) % 16 % 9,Nat.mod_lt _ (by decide)⟩

def swaps (n : ℕ) := (nine.map (readZero n)).Nodup

instance (n) : Decidable (swaps n) := by unfold swaps; infer_instance

theorem goodZero {n : ℕ} (h : swaps n) : Function.Bijective (readZero n) := by
  apply Finite.injective_iff_bijective.mp
  exact fun i j e => List.inj_on_of_nodup_map h (nine_mem i) (nine_mem j) e

structure Warp where
  packets : ℕ
  star : Fin 4
  zeros : ℕ

namespace Warp
variable (w : Warp)

noncomputable def packet := permEquiv w.packets
noncomputable def axis := (byStar w.star).trans (liftStar w.packet)

theorem facing_eq (i p) :
    facing (w.axis i) (w.packet p) = (facing i p ^^ facing w.star p) := by
  rw [axis,Equiv.trans_apply,lift_facing,toggle_side]

end Warp
end TomarPencil.Tiles
