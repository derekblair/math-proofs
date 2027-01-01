import MathProofs.HasseJump.CliqueTerm

/-! # Constraints at a union in a presentation

The two operands correspond to the old and arriving vertices.
The final graph can contain repeated links. Only the absence of a
cross edge at the union itself is needed for the rectangle argument.
-/

namespace HasseJump.Clique.Bipartite
open Finset Term

variable {V : Type} [DecidableEq V] {k : ℕ} {G : V → V → Prop}
  {l r : Term V (Fin k)} {d : Bool} {x y z q : V}

theorem rectangle (h : (fork l r).Context d G)
    (hx : x ∈ (fork l r).verts) (hy : y ∈ (fork l r).verts)
    (splitSide : x ∈ l.verts ↔ y ∉ l.verts) (xy : G x y)
    (hz : z ∈ (fork l r).verts) (eq : (fork l r).color x = (fork l r).color z) :
    G z y := by
  obtain ⟨F,spec⟩ := h.inside
  have cross : ¬ (fork l r).edge d x y := by
    rintro (⟨xl,yl,_⟩ | ⟨xr,yr,_⟩)
    · exact splitSide.mp xl yl
    · exact h.valid.2.2 x (splitSide.mpr (fun a => h.valid.2.2 y a yr)) xr
  have later := ((spec x hx y hy).mp xy).resolve_left cross
  rw [eq] at later
  exact (spec z hz y hy).mpr (.inr later)

/-- If y just arrived, a neighbour which distinguishes it from
a vertex of its colour must have arrived in the same operand. -/
theorem arrives (h : (fork l r).Context d G)
    (hy : y ∈ r.verts) (hx : x ∈ (fork l r).verts)
    (eq : (fork l r).color y = (fork l r).color x)
    (yes : G y q) (no : ¬ G x q) : q ∈ r.verts := by
  have here : y ∈ (fork l r).verts := mem_union_right _ hy
  by_cases present : q ∈ (fork l r).verts
  · rcases mem_union.mp present with old | now
    · have splitSide : y ∈ l.verts ↔ q ∉ l.verts :=
        ⟨fun yl => (h.valid.2.2 y yl hy).elim,fun nq => (nq old).elim⟩
      exact (no (rectangle h here present splitSide yes hx eq)).elim
    · exact now
  · exact (no ((h.outside y here x hx eq q present).1.mp yes)).elim

theorem same_operand (h : (fork l r).Context d G)
    (hx : x ∈ (fork l r).verts) (hy : y ∈ (fork l r).verts)
    (hz : z ∈ (fork l r).verts) (eq : (fork l r).color x = (fork l r).color z)
    (yes : G x y) (no : ¬ G z y) : x ∈ l.verts ↔ y ∈ l.verts := by
  constructor
  · intro xl
    by_contra ny
    exact no (rectangle h hx hy ⟨fun _ => ny,fun _ => xl⟩ yes hz eq)
  · intro yl
    by_contra nx
    exact no (rectangle h hx hy ⟨fun xl => (nx xl).elim,fun ny => (ny yl).elim⟩ yes hz eq)

/-- Two opposite guards, each sharing a colour with an anchor
missing the whole group, force a simultaneous arrival. -/
theorem together (h : (fork l r).Context d G) (W : Finset V)
    (present : W ⊆ (fork l r).verts) (a b s t : V) (ha : a ∈ W) (hb : b ∈ W)
    (hs : s ∈ l.verts) (ht : t ∈ l.verts)
    (ca : (fork l r).color a = (fork l r).color s)
    (cb : (fork l r).color b = (fork l r).color t)
    (miss : ∀ v ∈ W, ¬ G s v ∧ ¬ G t v)
    (pair : G a b) (cover : ∀ v ∈ W, G a v ∨ G b v)
    (newVertex : ∃ v ∈ W, v ∈ r.verts) : W ⊆ r.verts := by
  have S : s ∈ (fork l r).verts := mem_union_left _ hs
  have T : t ∈ (fork l r).verts := mem_union_left _ ht
  have both := same_operand h (present ha) (present hb) S ca pair (miss b hb).1
  have all (v) (hv : v ∈ W) : a ∈ l.verts ↔ v ∈ l.verts := by
    rcases cover v hv with edgeA | edgeB
    · exact same_operand h (present ha) (present hv) S ca edgeA (miss v hv).1
    · exact both.trans (same_operand h (present hb) (present hv) T cb edgeB (miss v hv).2)
  obtain ⟨w,hw,wr⟩ := newVertex
  intro v hv
  exact (mem_union.mp (present hv)).resolve_left fun vl =>
    h.valid.2.2 w ((all w hw).mp ((all v hv).mpr vl)) wr

end HasseJump.Clique.Bipartite
