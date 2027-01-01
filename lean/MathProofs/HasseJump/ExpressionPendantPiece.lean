import MathProofs.HasseJump.ExpressionPendantSocket
import MathProofs.HasseJump.ExpressionPendantPeel
import MathProofs.HasseJump.ExpressionPendantGuide

/-! # A path term with prescribed live and retired colours

Grow from the far end. Each new fork adds a singleton. Its left
operand is the suffix already built, even if edge directions alternate.
-/

namespace HasseJump.Clique.Search.Pendant
open Term Finset Exterior HasseTreedepth Param
open Profiles (target)

variable {V : Type} [DecidableEq V] {k : ℕ} {G : V → V → Prop}
  {D : Finset V → Prop} {S : Finset V} {x y : V} {a b c : Fin k}
  {u : Term V (Fin k)}

theorem third (room : 3 ≤ k) (a b : Fin k) : ∃ c : Fin k, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have sub : (univ : Finset (Fin k)) ⊆ {a,b} := by
    intro z _
    by_cases e : z = a
    · simp [e]
    · simp [h z e]
  have le := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_univ,Fintype.card_fin,card_singleton] at le
  omega

private def appendRoot (u : Term V (Fin k)) (x : V) (a c b : Fin k) (forward : Bool) :=
  let t := fork u (leaf x a)
  paint c b (bif forward then link a c t else link c a t)

theorem extend (piece : Piece true G D S y c b u) (old : y ∈ S) (fresh : x ∉ S)
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b)
    (one : D {x}) (more : D (insert x S)) (loop : ¬ G x x)
    (adj : touches G x y) (asym : G x y → ¬ G y x)
    (only : ∀ w ∈ S, touches G x w → w = y) :
    ∃ t, Piece true G D (insert x S) x a b t := by
  classical
  let f := decide (G x y)
  let t := appendRoot u x a c b f
  have nx : x ∉ u.verts := piece.support.symm ▸ fresh
  have valid : (fork u (leaf x a)).Valid :=
    ⟨piece.valid,trivial,fun w m h => nx ((mem_singleton.mp h) ▸ m)⟩
  have guided : Guided D (fork u (leaf x a)) := by
    refine ⟨?_,piece.guide,one⟩
    rw [piece.support,verts,union_comm,singleton_union]
    exact more
  have prev (w) (m : w ∈ S) : w ∈ u.verts := piece.support.symm ▸ m
  have col (w) (m : w ∈ S) : u.color w = c ↔ w = y := by
    by_cases e : w = y
    · simp [e,piece.root]
    · simp [e,piece.rest w m e,Ne.symm cb]
  have diff (w) (m : w ∈ S) : u.color w ≠ a := by
    by_cases e : w = y
    · rw [e,piece.root]; exact ca
    · rw [piece.rest w m e]; exact Ne.symm ab
  have contact (w) (m : w ∈ S) :
      (G x w ↔ w = y ∧ f = true) ∧ (G w x ↔ w = y ∧ f = false) := by
    by_cases e : w = y
    · subst w
      have rev : G y x ↔ ¬ G x y :=
        ⟨fun h a => asym a h,fun h => adj.resolve_left h⟩
      simp [f,rev]
    exact ⟨iff_of_false (fun h => e (only w m (.inl h))) (fun h => e h.1),
      iff_of_false (fun h => e (only w m (.inr h))) (fun h => e h.1)⟩
  refine ⟨t,?_,?_,?_,?_,?_,?_⟩
  · cases e : f <;> simp only [t,appendRoot,e,Bool.cond_false,Bool.cond_true] <;>
      exact ⟨valid,by first | exact ca | exact Ne.symm ca⟩
  · cases e : f <;> simp only [t,appendRoot,e,Bool.cond_false,Bool.cond_true] <;> exact guided
  · cases e : f <;> simp [t,appendRoot,e,verts,piece.support,union_comm]
  · cases e : f <;> simp [t,appendRoot,e,color,nx,recode,Ne.symm ca]
  · intro w m ne
    have mw := (mem_insert.mp m).resolve_left ne
    by_cases eq : w = y
    · subst w
      cases e : f <;> simp [t,appendRoot,e,color,prev y old,recode,piece.root]
    cases e : f <;> simp [t,appendRoot,e,color,prev w mw,recode,piece.rest w mw eq,Ne.symm cb]
  · intro w m z n
    rcases mem_insert.mp m with rfl|mw <;> rcases mem_insert.mp n with rfl|mz
    · cases e : f <;> simp [t,appendRoot,e,edge,color,nx,rect,Ne.symm ca,loop]
    · have ne : z ≠ w := fun eq => fresh (eq ▸ mz)
      rw [(contact z mz).1]
      cases e : f <;> simp [t,appendRoot,e,edge,color,nx,prev z mz,verts,ne,
        rect,Ne.symm ca,col z mz]
    · have ne : w ≠ z := fun eq => fresh (eq ▸ mw)
      rw [(contact w mw).2]
      cases e : f <;> simp [t,appendRoot,e,edge,color,nx,prev w mw,verts,ne,
        rect,Ne.symm ca,col w mw]
    · have ne : w ≠ x := fun eq => fresh (eq ▸ mw)
      cases e : f <;> simp [t,appendRoot,e,edge,color,prev w mw,prev z mz,verts,ne,
        rect,diff w mw,diff z mz,piece.arcs w mw z mz]

end HasseJump.Clique.Search.Pendant
