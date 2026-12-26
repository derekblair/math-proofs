import MathProofs.HasseJump.CliqueTerm

/-! # One orientation bit at each cut of a Hasse expression

A base label and the existence of an outgoing cover across the cut determine
both directed outside neighbourhoods. The remaining bit separates siblings.
-/

namespace HasseJump.Clique
open HasseTreedepth Term

variable {V K : Type}

abbrev Hue (K : Type) := K × Bool × Bool

def und (D : V → V → Prop) (x y : V) := D x y ∨ D y x

theorem shortcut {lt : V → V → Prop} [IsStrictOrder V lt] {a b c d : V}
    (ab : Covers lt a b) (bc : Covers lt b c) (cd : Covers lt c d) :
    ¬ und (Covers lt) a d := by
  rintro (ad | da)
  · exact ad.2 b ab.1 (trans_of lt bc.1 cd.1)
  · exact irrefl_of lt a (trans_of lt ab.1 (trans_of lt bc.1 (trans_of lt cd.1 da.1)))

variable [DecidableEq V] [Fintype V]

def sends (D : V → V → Prop) [DecidableRel D] (X : Finset V) (x : V) : Bool :=
  decide (∃ z, z ∉ X ∧ D x z)

theorem sends_iff {D : V → V → Prop} [DecidableRel D] {X : Finset V} {x : V} :
    sends D X x = true ↔ ∃ z, z ∉ X ∧ D x z := by
  simp only [sends,decide_eq_true_eq]

variable [DecidableEq K] {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
  {t : Term V K}

private theorem copy_out (h : t.Twins (und (Covers lt))) {a b z : V}
    (ha : a ∈ t.verts) (hb : b ∈ t.verts) (e : t.color a = t.color b)
    (bit : sends (Covers lt) t.verts a = sends (Covers lt) t.verts b)
    (hz : z ∉ t.verts) (az : Covers lt a z) : Covers lt b z := by
  by_contra hn
  have zb := ((h a ha b hb e z hz).1.mp (Or.inl az)).resolve_left hn
  obtain ⟨y,hy,by'⟩ := sends_iff.mp (bit.symm.trans (sends_iff.mpr ⟨z,hz,az⟩))
  exact shortcut az zb by' ((h a ha b hb e y hy).1.mpr (Or.inl by'))

theorem profile (h : t.Twins (und (Covers lt))) {a b z : V}
    (ha : a ∈ t.verts) (hb : b ∈ t.verts) (e : t.color a = t.color b)
    (bit : sends (Covers lt) t.verts a = sends (Covers lt) t.verts b)
    (hz : z ∉ t.verts) :
    (Covers lt a z ↔ Covers lt b z) ∧ (Covers lt z a ↔ Covers lt z b) := by
  have out : Covers lt a z ↔ Covers lt b z :=
    ⟨copy_out h ha hb e bit hz, copy_out h hb ha e.symm bit.symm hz⟩
  refine ⟨out, ?_, ?_⟩
  · intro za
    apply ((h a ha b hb e z hz).1.mp (Or.inr za)).resolve_left
    intro bz
    exact irrefl_of lt z (trans_of lt za.1 (out.mpr bz).1)
  · intro zb
    apply ((h a ha b hb e z hz).1.mpr (Or.inr zb)).resolve_left
    intro az
    exact irrefl_of lt z (trans_of lt zb.1 (out.mp az).1)

/-- Invariant of the converted term at one cut. -/
structure Tracks (D : V → V → Prop) [DecidableRel D] (t : Term V K)
    (side : Bool) (u : Term V (Hue K)) : Prop where
  valid : u.Valid
  support : u.verts = t.verts
  colors : ∀ x ∈ t.verts, u.color x = (t.color x, side, sends D t.verts x)
  arcs : ∀ x ∈ t.verts, ∀ y ∈ t.verts, u.edge true x y ↔ D x y

theorem Tracks.twins {s : Bool} {u : Term V (Hue K)}
    (ok : Tracks (Covers lt) t s u) (h : t.Twins (und (Covers lt))) :
    u.Twins (Covers lt) := by
  intro a ha b hb e z hz
  rw [ok.support] at ha hb hz
  rw [ok.colors a ha,ok.colors b hb] at e
  exact profile h ha hb (congrArg Prod.fst e) (congrArg (fun q : Hue K => q.2.2) e) hz

end HasseJump.Clique
