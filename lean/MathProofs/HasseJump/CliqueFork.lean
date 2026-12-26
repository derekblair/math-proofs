import MathProofs.HasseJump.CliqueProfile

/-! # The two palettes just before a cross join

Within a side the induced digraph is already complete. A colour still
determines both directions of every contact beyond its own side, including
contacts with the other child. A surviving outgoing contact was already
visible to the child.
-/

namespace HasseJump.Clique
open HasseTreedepth Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K]

def bank (w : Term V (Hue K)) (x : V) := (w.color x).2.1

structure Ready (D : V → V → Prop) (t : Term V K) (w : Term V (Hue K)) : Prop where
  valid : w.Valid
  support : w.verts = t.verts
  base : ∀ x ∈ w.verts, (w.color x).1 = t.color x
  internal : ∀ x ∈ w.verts, ∀ y ∈ w.verts,
    w.edge true x y ↔ D x y ∧ bank w x = bank w y
  copies : ∀ x ∈ w.verts, ∀ y ∈ w.verts, w.color x = w.color y →
    ∀ z, (z ∉ w.verts ∨ bank w z ≠ bank w x) → (D x z ↔ D y z) ∧ (D z x ↔ D z y)
  live : ∀ x ∈ w.verts, ∀ z ∉ w.verts, D x z → (w.color x).2.2 = true

variable {l r : Term V K} {a b : Term V (Hue K)}
  {lt : V → V → Prop} [Fintype V] [DecidableRel lt] [IsStrictOrder V lt]

theorem fork_ready (ctx : (fork l r).Context false (und (Covers lt)))
    (ha : Tracks (Covers lt) l false a) (hb : Tracks (Covers lt) r true b) :
    Ready (Covers lt) (fork l r) (fork a b) := by
  have sep := ctx.valid.2.2
  have rev : ∀ x ∈ r.verts, x ∉ l.verts := fun x hx hl => sep x hl hx
  have verts_eq : (fork a b).verts = l.verts ∪ r.verts := by
    rw [verts,ha.support,hb.support]
  have ca : ∀ x ∈ l.verts, (fork a b).color x = a.color x := by
    intro x hx
    rw [color,ha.support,ite_eq_left hx]
  have cb : ∀ x ∈ r.verts, (fork a b).color x = b.color x := by
    intro x hx
    rw [color,ha.support,ite_eq_right (rev x hx)]
  have ba : ∀ x ∈ l.verts, bank (fork a b) x = false := by
    intro x hx
    rw [bank,ca x hx,ha.colors x hx]
  have bb : ∀ x ∈ r.verts, bank (fork a b) x = true := by
    intro x hx
    rw [bank,cb x hx,hb.colors x hx]
  have mixed : ∀ x ∈ l.verts, ∀ y ∈ r.verts, (fork a b).color x ≠ (fork a b).color y := by
    intro x hx y hy e
    have h : bank (fork a b) x = bank (fork a b) y :=
      congrArg (fun q : Hue K => q.2.1) e
    rw [ba x hx,bb y hy] at h
    contradiction
  refine ⟨⟨ha.valid,hb.valid,?_⟩,verts_eq,?_,?_,?_,?_⟩
  · rw [ha.support,hb.support]
    exact sep
  · intro x hx
    rw [verts_eq,mem_union] at hx
    rcases hx with hx | hx
    · rw [ca x hx,ha.colors x hx,color,ite_eq_left hx]
    · rw [cb x hx,hb.colors x hx,color,ite_eq_right (rev x hx)]
  · intro x hx y hy
    rw [verts_eq,mem_union] at hx hy
    rw [edge,ha.support,hb.support]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [ba x hx,ba y hy,ha.arcs x hx y hy]
      simp [hx,hy,sep x hx]
    · rw [ba x hx,bb y hy]
      simp [rev y hy,sep x hx]
    · rw [bb x hx,ba y hy]
      simp [rev x hx,sep y hy]
    · rw [bb x hx,bb y hy,hb.arcs x hx y hy]
      simp [hx,hy,rev x hx]
  · intro x hx y hy e z hz
    rw [verts_eq,mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [ca x hx,ca y hy] at e
      have ta := ha.twins ctx.left.outside
      rw [Term.Twins,ha.support] at ta
      apply ta x hx y hy e z
      intro h
      rcases hz with hz | hz
      · rw [verts_eq] at hz
        exact hz (mem_union_left _ h)
      · exact hz ((ba z h).trans (ba x hx).symm)
    · exact (mixed x hx y hy e).elim
    · exact (mixed y hy x hx e.symm).elim
    · rw [cb x hx,cb y hy] at e
      have tb := hb.twins ctx.right.outside
      rw [Term.Twins,hb.support] at tb
      apply tb x hx y hy e z
      intro h
      rcases hz with hz | hz
      · rw [verts_eq] at hz
        exact hz (mem_union_right _ h)
      · exact hz ((bb z h).trans (bb x hx).symm)
  · intro x hx z hz xz
    rw [verts_eq,mem_union] at hx hz
    rcases hx with hx | hx
    · rw [ca x hx,ha.colors x hx]
      exact sends_iff.mpr ⟨z,fun h => hz (Or.inl h),xz⟩
    · rw [cb x hx,hb.colors x hx]
      exact sends_iff.mpr ⟨z,fun h => hz (Or.inr h),xz⟩

end HasseJump.Clique
