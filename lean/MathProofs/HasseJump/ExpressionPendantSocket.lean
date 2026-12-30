import MathProofs.HasseJump.ExpressionPendantGrow

/-! # Replacing the far side of a single edge

Only the root of the inserted term needs a live colour. The second
colour can also be held by a retained vertex. Its inactivity, not its
absence, prevents unintended contacts.
-/

namespace HasseJump.Clique.Search.Pendant
open Term Finset Exterior

variable {V K : Type} [DecidableEq V] [DecidableEq K]

structure Piece (d : Bool) (G : V → V → Prop) (D : Finset V → Prop) (S : Finset V)
    (y : V) (a b : K) (u : Term V K) : Prop where
  valid : u.Valid
  guide : Guided D u
  support : u.verts = S
  root : u.color y = a
  rest : ∀ w ∈ S, w ≠ y → u.color w = b
  arcs : ∀ x ∈ S, ∀ w ∈ S, u.edge d x w ↔ G x w

namespace Strip

structure Socket (s : Strip V) (i : Fin 4) (S : Finset V) : Prop where
  root : s.v i.succ ∈ S
  all : s.E ⊆ S
  part : ∀ w ∈ S, s.tip w ∨ w ∈ s.E
  cross : ∀ x ∉ S, ∀ w ∈ S, touches s.G x w → x = s.v i.castSucc ∧ w = s.v i.succ

variable {s : Strip V} {i : Fin 4} {z : V} {f : Future K} {S : Finset V} {t u : Term V K}

theorem splice (h : s.Site f t i z) (cut : s.Socket i S)
    (piece : Piece s.d s.G s.D S (s.v i.succ) (t.color (s.v i.succ)) (t.color z) u)
    (loop : ∀ x, ¬ s.G x x) :
    s.Grown f t (fork (without S t) u) := by
  let y := s.v i.succ
  have old (x) (p : s.tip x) : x ∈ t.verts := by
    obtain ⟨j,_,rfl⟩ := p
    exact h.all j
  have mz := old _ h.old
  have my : y ∈ t.verts := h.all _
  have mem (x) : x ∈ u.verts ↔ x ∈ S := by rw [piece.support]
  have echo (x) (m : x ∈ S) :
      (x = y ∧ u.color x = t.color y) ∨ u.color x = t.color z := by
    by_cases eq : x = y
    · exact .inl ⟨eq,eq.symm ▸ (show u.color y = t.color y from piece.root)⟩
    exact .inr (piece.rest x m eq)
  have inherit (x) (m : x ∈ S) : ∃ w ∈ t.verts, u.color x = t.color w := by
    rcases echo x m with ⟨_,c⟩|c
    · exact ⟨_,my,c⟩
    · exact ⟨_,mz,c⟩
  have right : Fits s.d s.G f u := by
    refine ⟨piece.valid,?_⟩
    intro x hx w hw
    rw [piece.arcs x ((mem x).mp hx) w ((mem w).mp hw)]
    refine ⟨Or.inl,fun e => e.elim id fun a => False.elim ?_⟩
    rcases echo x ((mem x).mp hx) with ⟨_,c⟩|c
    · rw [c] at a
      rcases echo w ((mem w).mp hw) with ⟨_,b⟩|b
      · rw [b] at a
        exact loop y ((h.fits.arcs _ my _ my).mpr (.inr a))
      · rw [b] at a
        exact h.off _ my (.inr a)
    · obtain ⟨v,mv,b⟩ := inherit w ((mem w).mp hw)
      rw [c,b] at a
      exact h.off _ mv (.inl a)
  have joins : Between s.G f (without S t) u := by
    intro x hx w hw
    obtain ⟨mx,nx⟩ := (kept _ _ _).mp hx
    have mw := (mem w).mp hw
    rw [kept_color nx]
    rcases echo w mw with ⟨rfl,c⟩|c
    · rw [c]
      refine ⟨⟨fun e => ?_,fun a => (h.fits.arcs x mx _ my).mpr (.inr a)⟩,
        ⟨fun e => ?_,fun a => (h.fits.arcs _ my x mx).mpr (.inr a)⟩⟩
      · obtain ⟨rfl,_⟩ := cut.cross x nx _ mw (.inl e)
        exact h.port.1 e
      · obtain ⟨rfl,_⟩ := cut.cross x nx _ mw (.inr e)
        exact h.port.2 e
    · rw [c]
      have diff : w ≠ y := by
        intro eq
        rw [eq] at c
        exact h.diff (piece.root.symm.trans c)
      have no (e : touches s.G x w) := diff (cut.cross x nx w mw e).2
      exact ⟨iff_of_false (fun e => no (.inl e)) (fun a => h.off _ mx (.inr a)),
        iff_of_false (fun e => no (.inr e)) (fun a => h.off _ mx (.inl a))⟩
  have sep (x) (a : x ∈ (without S t).verts) (b : x ∈ u.verts) :=
    ((kept _ _ _).mp a).2 ((mem x).mp b)
  have free (x) (a : x ∈ (without S t).verts) := h.bare x ((kept _ _ _).mp a).1
  refine ⟨combine (kept_fits S h.fits) right sep joins,
    ⟨s.large _ (fun x m => mem_union_right _ ((mem x).mpr (cut.all m))),
     guided_subsets (fun _ sub => s.small _ fun x m => free x (sub m)),piece.guide⟩,?_,?_⟩
  · intro x
    rw [verts,mem_union,kept,mem]
    constructor
    · rintro (⟨a,_⟩|a)
      · exact .inl a
      · exact (cut.part x a).imp_left (old x)
    · rintro (a|a)
      · by_cases b : x ∈ S
        · exact .inr b
        exact .inl ⟨a,b⟩
      exact .inr (cut.all a)
  · intro x m
    rw [color]
    split
    next a => exact ⟨x,((kept _ _ _).mp a).1,kept_color ((kept _ _ _).mp a).2 t,.inl rfl⟩
    next a =>
      have mx := (mem x).mp ((mem_union.mp m).resolve_left a)
      rcases echo x mx with ⟨e,c⟩|c
      · exact ⟨y,my,c,.inl e⟩
      · exact ⟨z,mz,c,.inr ⟨cut.part x mx,h.old⟩⟩

end Strip
end HasseJump.Clique.Search.Pendant
