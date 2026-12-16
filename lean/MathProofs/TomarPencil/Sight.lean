import MathProofs.TomarPencil.PanelCover
import MathProofs.TomarPencil.Simultaneous

/-! A common numbering and three independently sorted grids give a
simultaneous naming. Packet permutations act on the last three stars. -/
namespace TomarPencil
open Tiles Finset

namespace Tiles
def three {α : Type*} (a b c : α) (p : Fin 3) : α :=
  if p = 0 then a else if p = 1 then b else c

abbrev Picture := Fin 3 → ℕ
abbrev Box := Fin 3 → List ℕ
def picture (r : Picture) : Chart := ⟨plain (r 0),plain (r 1),plain (r 2)⟩

theorem panel_at (r : Picture) (p) : (picture r).atPacket p = plain (r p) := by
  fin_cases p <;> rfl

def up (e : Fin 3 ≃ Fin 3) : Fin 4 → Fin 4 := Fin.cases 0 fun i => (e i).succ

theorem up_inv (e : Fin 3 ≃ Fin 3) (i : Fin 4) : up e.symm (up e i) = i := by
  cases i using Fin.cases <;> simp [up]

def liftStar (e : Fin 3 ≃ Fin 3) : Fin 4 ≃ Fin 4 :=
  ⟨up e,up e.symm,up_inv e,up_inv e.symm⟩

theorem lift_facing (e : Fin 3 ≃ Fin 3) (i p) :
    facing (liftStar e i) (e p) = facing i p := by
  change facing (up e i) _ = _
  cases i using Fin.cases <;> simp [up,facing,side]

end Tiles

namespace Board
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L}

theorem View.axis {p x} {V : B.View p x} (h : B.Valid) (v : V.Axes) (b : Bool) :
    ∃ f : Fin 3 → P, Function.Injective f ∧ (∀ u, u ∈ B.pool p b ↔ ∃ i, f i = u) ∧
      ∀ i t, f i ∈ B.posts (V.cell t) ↔ axisIndex b t = i := by
  obtain ⟨f,g,i,j,k,m,w⟩ := v
  have ne (a b) : f a ≠ g b :=
    fun e => Bool.false_ne_true (h.apart _ _ _ _ _ (k a) (e.symm ▸ m b)).2
  have sur (d) (f : Fin 3 → P) (inj : Function.Injective f) (e : ∀ i, f i ∈ B.pool p d) (u) :
      u ∈ B.pool p d ↔ ∃ i, f i = u := by
    have z : univ.image f = B.pool p d :=
      eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => e i))
        (by rw [h.points,card_image_of_injective _ inj]; decide)
    rw [← z]
    simp
  cases b
  · refine ⟨f,i,sur _ _ i k,?_⟩
    intro a t
    rw [w,mem_insert,mem_singleton,i.eq_iff]
    simp [ne,axisIndex,eq_comm (a := a)]
  refine ⟨g,j,sur _ _ j m,?_⟩
  intro a t
  rw [w,mem_insert,mem_singleton,j.eq_iff]
  simp [Ne.symm (ne _ _),axisIndex,eq_comm (a := a)]

theorem Numbered.naming {s : Columns.TypeCode} (N : B.Numbered (profile s))
    (h : B.Valid) {x : Fin 3 → Cell} {r : Picture}
    (seen : ∀ p, N.InPanel p (x p) (r p)) : Nonempty (B.Naming (picture r)) := by
  choose V axes ends using seen
  choose post inj pool atPost using fun i p => View.axis h (axes p) (facing i p)
  refine ⟨⟨N.packet,liftStar N.packet,N.zero,fun p => (V p).cell,post,N.inj,
    fun p => (V p).inj,inj,N.range,?_,?_,?_,atPost⟩⟩
  · intro p l
    rw [(V p).grid]
    simp
  · intro i p u
    rw [lift_facing]
    exact pool i p u
  intro p t z
  rw [panel_at]
  exact ends p t z

end Board
end TomarPencil
