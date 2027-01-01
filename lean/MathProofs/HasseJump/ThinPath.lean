import MathProofs.HasseJump.ThinDecision
import MathProofs.HasseJump.SixCycleIntervals
import MathProofs.HasseJump.SixCycleWidth

/-! # Width of the thin-set reduction

The core is present throughout. Each set uses the same two labels per row
at its own time. No vertex belonging to a set has a neighbour belonging
to another set.
-/

namespace HasseJump.Thin
open HasseTreedepth SixCycle

abbrev Names (q : ℕ) := Core q ⊕ (Fin q × Bool)

theorem card_names (q : ℕ) : Fintype.card (Names q) = 4*q+1 := by
  simp only [Names,Core,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def source (q m : ℕ) : Intervals (Point q m) (Names q) where
  lo := Sum.elim (fun _ => 0) (fun p => p.1.val)
  hi := Sum.elim (fun _ => m) (fun p => p.1.val)
  key := Sum.elim Sum.inl (fun p => Sum.inr p.2)
  nonempty := by
    rintro (x|p)
    · exact Nat.zero_le _
    · exact le_rfl
  separate := by
    rintro (x|⟨c,p⟩) (y|⟨d,s⟩) h k eq
    · exact congrArg Sum.inl (Sum.inl.inj eq)
    · simp at eq
    · simp at eq
    · have cd : c = d := Fin.ext (le_antisymm h k)
      have ps : p = s := Sum.inr.inj eq
      rw [cd,ps]

variable {q m : ℕ} (I : Input q m)

theorem source_step (x y : Point q m) (e : step I x y) : (source q m).Meets x y := by
  rcases x with x | ⟨c,r,b⟩ <;> rcases y with y | ⟨d,s,a⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _,d.isLt.le⟩
  · exact ⟨c.isLt.le,Nat.zero_le _⟩
  · have cd : c = d := e.1
    subst d
    exact ⟨le_rfl,le_rfl⟩

theorem source_graph : (source q m).Supports (graph I).underlying.Adj := by
  rintro x y (e|e)
  · exact source_step I x y ((arc I x y).mp e)
  · exact (source q m).swap (source_step I y x ((arc I y x).mp e))

theorem source_path : PathwidthLE (graph I).underlying.Adj (4*q) :=
  (source q m).path (source_graph I) (card_names q).le

theorem target_tree : TreewidthLE (HasseAdj (rel (graph I))) (8*q+1) := by
  obtain ⟨D,_⟩ := source_path I
  rw [show 8*q+1 = 2*(4*q)+1 by omega]
  exact width (graph I) ⟨D⟩

/-- The private vertices occupy one extra group of four labels on a path.
The tree construction above can instead branch off the doubled bags. -/
theorem target_path : PathwidthLE (HasseAdj (rel (graph I))) (8*q+5) := by
  let num := (Fintype.equivFin ↥((graph I).arcs)).toEmbedding
  apply (layout (graph I) (source q m) num).path
    (layout_hasse (graph I) (source q m) num (source_graph I))
  rw [card_keys,card_names]
  omega

end HasseJump.Thin
