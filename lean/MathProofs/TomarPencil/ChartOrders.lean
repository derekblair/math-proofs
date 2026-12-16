import MathProofs.TomarPencil.SpreadBranches
import MathProofs.TomarPencil.ChartIndex

/-! Coordinates for the two orientations. At (k,l) the common
side has index k-l and label -k-l. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset TomarPencil.Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {t : L} {F : Finset (Finset L)}

def rot (Q : S.Selection U D o) (k : Ix) :=
  if k = 0 then Q else if k = 1 then Q.turn else Q.turn.turn

def flip (i : Ix) := slot 0 i

def front (Q : S.Selection U D o) (k : Ix) := Q.rot k
def back (Q : S.Selection U D o) (l : Ix) := Q.rev.rot (flip l)

def sideAt (Q : S.Selection U D o) (i : Ix) :=
  if i = 0 then Q.V else if i = 1 then Q.W else Q.X
def markAt (Q : S.Selection U D o) (i : Ix) :=
  if i = 0 then Q.I else if i = 1 then Q.J else Q.H

theorem mark_mem (Q : S.Selection U D o) (i : Ix) : Q.markAt i ∈ D := by
  rcases three i with rfl|rfl|rfl
  · exact Q.i
  · exact Q.j
  exact Q.h

theorem mark_inj (Q : S.Selection U D o) : Function.Injective Q.markAt := by
  intro i j
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    first | exact fun _ => rfl | exact fun h => (Q.ij h).elim | exact fun h => (Q.ih h).elim |
      exact fun h => (Q.jh h).elim | exact fun h => (Q.ij.symm h).elim |
      exact fun h => (Q.ih.symm h).elim | exact fun h => (Q.jh.symm h).elim

theorem side_inj (Q : S.Selection U D o) : Function.Injective Q.sideAt := by
  intro i j
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
    first | exact fun _ => rfl | exact fun h => (Q.quad.vw h).elim | exact fun h => (Q.quad.vx h).elim |
      exact fun h => (Q.quad.wx h).elim | exact fun h => (Q.quad.vw.symm h).elim |
      exact fun h => (Q.quad.vx.symm h).elim | exact fun h => (Q.quad.wx.symm h).elim

theorem side_mem (Q : S.Selection U D o) (i : Ix) : Q.sideAt i ∈ Q.sides := by
  rcases three i with rfl|rfl|rfl <;> simp [sideAt,sides]

theorem side_surj (Q : S.Selection U D o) {V : Finset P} (i : V ∈ Q.sides) :
    ∃ k, Q.sideAt k = V := by
  simp only [sides,mem_insert,mem_singleton] at i
  rcases i with rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem joint (Q : S.Selection U D o) (k l : Ix) :
    (Q.front k).JoinAt (Q.back l) (Q.sideAt (slot k l)) (Q.markAt (diag k l)) := by
  rcases three k with rfl|rfl|rfl <;> rcases three l with rfl|rfl|rfl
  · exact (Q.front 0).join_v
  · exact (Q.front 0).join_x
  · exact (Q.front 0).join_w
  · exact (Q.front 1).join_w
  · exact (Q.front 1).join_v
  · exact (Q.front 1).join_x
  · exact (Q.front 2).join_x
  · exact (Q.front 2).join_w
  · exact (Q.front 2).join_v

theorem rev_front (Q : S.Selection U D o) (k : Ix) :
    (Q.front k).rev = Q.back k := by rcases three k with rfl|rfl|rfl <;> rfl

theorem front_label (Q : S.Selection U D o) (k : Ix) :
    (Q.front k).I = Q.markAt k := by rcases three k with rfl|rfl|rfl <;> rfl

theorem front_sides (Q : S.Selection U D o) (k : Ix) :
    (Q.front k).sides = Q.sides := by rcases three k with rfl|rfl|rfl <;> rfl

theorem back_sides (Q : S.Selection U D o) (k : Ix) :
    (Q.back k).sides = Q.sides := by rcases three k with rfl|rfl|rfl <;> rfl

theorem rot_heavy (Q : S.Selection U D o) (k : Ix) : (Q.rot k).heavy = Q.heavy := by
  rcases three k with rfl|rfl|rfl
  · rfl
  · exact Q.heavy_turn
  exact Q.turn.heavy_turn.trans Q.heavy_turn

theorem rot_freq (Q : S.Selection U D o) (k : Ix) {c : P} (a : c ∈ S.extra) :
    T.freq (Q.rot k).rows c = T.freq Q.rows c := by
  rcases three k with rfl|rfl|rfl
  · rfl
  · exact Q.turn_freq (.inr a)
  exact (Q.turn.turn_freq (.inr a)).trans (Q.turn_freq (.inr a))

theorem rot_disjoint (Q : S.Selection U D o) {i j : Ix} (n : i ≠ j) :
    Disjoint (Q.rot i).rows (Q.rot j).rows := by
  rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl
  · exact (n rfl).elim
  · exact Q.turn_disjoint
  · exact Q.turn.turn.turn_disjoint.symm
  · exact Q.turn_disjoint.symm
  · exact (n rfl).elim
  · exact Q.turn.turn_disjoint
  · exact Q.turn.turn.turn_disjoint
  · exact Q.turn.turn_disjoint.symm
  · exact (n rfl).elim

theorem cycle.rotated {p : S.Selection U D o → Prop} (h : Q.cycle p) (k : Ix) :
    (Q.rot k).cycle p := by
  rcases three k with rfl|rfl|rfl
  · exact h
  · exact ⟨h.2.1,h.2.2,h.1⟩
  exact ⟨h.2.2,h.1,h.2.1⟩

structure Input (Q : S.Selection U D o) (F : Finset (Finset L)) : Prop where
  pack : S.Packing U D o F
  mixed : Q.cycle ThreePairs ∧ Q.rev.cycle ThreePairs
  layouts : ∀ N : S.Selection U D o, Nonempty N.Layout

theorem Input.at_diag (a : Input Q F) (d : Ix) :
    (Q.front d).cycle ThreePairs ∧ (Q.front d).rev.cycle ThreePairs := by
  rw [rev_front]
  exact ⟨a.mixed.1.rotated d,a.mixed.2.rotated (flip d)⟩

end TomarPencil.TD.Skeleton.Selection
