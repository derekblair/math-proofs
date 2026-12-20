import MathProofs.ATSPCore.CellWriteTree
import MathProofs.ATSPCore.CellTreePrograms

/-! The seven cell commands are assembled from their rooms. Each lies in a
room of cells bounded in its dimensions (`CellTreePrograms`), so the assembler
of `CellWriteTree` writes, from every store, the numbers of the lines of such
a room, the blueprint of its nodes and then its image, within the sixth power
of the largest of its room bound, its code bound and the width of its loop
bounds, plus two, touching no other cell. -/
namespace ATSPCore.Build
open Circuit ATSPCore.Cells ATSPCore.Emit

/-- The recognition search is assembled from its room within the sixth power
of the largest of its room bound, its code bound and the number of labels,
plus two. -/
theorem assembled_search {X V : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    {c : Net (X ⊕ V) V} {d g : ℕ} (o : Emit.Order V) (hg : c.ops.length ≤ g) :
    Assembles (searchCmd o c d) (searchRoomBound (Fintype.card X) (Fintype.card V) g d)
      (searchCode (Fintype.card V) g d) (Fintype.card V) :=
  (laidOut_search o hg).assembles

/-- The front end is assembled from its room within the sixth power of the
largest of its room bound, its code bound and the number of labels, plus two. -/
theorem assembled_front (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    [DecidableEq I] (b : ℕ) (o : Emit.Order V) (J K : ℕ) :
    Assembles (frontCmd V I b o J K) (frontRoomBound (Fintype.card V) (Fintype.card I) b J K)
      (frontCode (Fintype.card V) (Fintype.card I) b J K) (Fintype.card V) :=
  (laidOut_front V I b o J K).assembles

/-- The midpoint evaluator is assembled from its room within the sixth power
of the largest of its room bound, its code bound and its width, plus two. -/
theorem assembled_eval {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq V] [DecidableEq Q] {b : ℕ}
    (ov : Emit.Order V) (oq : Emit.Order Q) (c : Arithmetic b) (n j : ℕ) :
    Assembles (evalCmd ov oq c n j) (evalRoomBound ov.items.length oq.items.length b n j)
      (evalCode ov.items.length oq.items.length b n j) (evalWidth oq.items.length n) :=
  (laidOut_eval ov oq c n j).assembles

/-- The fallback is assembled from its room within the sixth power of the
largest of its room bound, its code bound and its width, plus two. -/
theorem assembled_fall {V : Type} [Fintype V] [DecidableEq V] {b e : ℕ} (ov : Emit.Order V)
    (c : Arithmetic e) (n j : ℕ) (a : V) :
    Assembles (fallCmd (b := b) ov c n j a) (fallRoomBound (Fintype.card V) b e n j)
      (fallCode (Fintype.card V) e n j) (evalWidth ov.items.length n) :=
  (laidOut_fall ov c n j a).assembles

/-- The recovery is assembled from its room within the sixth power of the
largest of its room bound, its code bound and its width, plus two; the room
of the kits is a hypothesis. -/
theorem assembled_recover (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I] [DecidableEq V]
    [DecidableEq I] (b e : ℕ) (o : Emit.Order V) (J K : ℕ) (c : Arithmetic e) (j : ℕ)
    (opt : ℕ → Cmd (RunCell V I b e)) {C v W : ℕ} (Ω : Finset (RunCell V I b e))
    (hC : ∀ t, (opt t).size ≤ C) (hT : ∀ t, (opt t).top ≤ 2 ^ v) (hΩ : ∀ t, (opt t).cells ⊆ Ω)
    (hW : Ω.card ≤ W) :
    Assembles (recoverCmd o J K c j opt) (recoverRoomBound (Fintype.card V) (Fintype.card I) b J K e j W)
      (recoverCode (Fintype.card V) (Fintype.card I) b J K e j C)
      (recoverWidth (Fintype.card V) o.items.length v) :=
  (laidOut_recover V I b e o J K c j opt Ω hC hT hΩ hW).assembles

/-- The guess search is assembled from its room within the sixth power of the
largest of its room bound, its code bound and its width, plus two. -/
theorem assembled_guessSearch (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b a : ℕ) (o : Emit.Order V) (m : ℕ) :
    Assembles (guessSearchCmd V I b a o m)
      (guessRoomBound (Fintype.card V) (Fintype.card I) a b (guessGates (Fintype.card V) a b)
        (min m (Fintype.card V)))
      (guessCmdCode (Fintype.card V) (guessGates (Fintype.card V) a b) a)
      (Fintype.card V * Fintype.card V + 1) :=
  (laidOut_guessSearch V I b a o m).assembles

/-- The enumeration of small targets is assembled from its room within the
sixth power of the largest of its room bound, its code bound and its width,
plus two. -/
theorem assembled_smallSearch (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b k a : ℕ) :
    Assembles (smallSearchCmd V I b k a) (smallRoomBound (Fintype.card V) (Fintype.card I) k a b)
      (smallCode (Fintype.card V) k a b) (max (Fintype.card V) a) :=
  (laidOut_smallSearch V I b k a).assembles

end ATSPCore.Build
