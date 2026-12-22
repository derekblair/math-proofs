import MathProofs.TomarPencil.CodedRows
import MathProofs.TomarPencil.RowFacts

/-! A simultaneous labeling uses one numbering of zeros and cells,
independent of the direction. The labeling mentions no admissible rows,
slots, tapes, or mask tables. -/
namespace TomarPencil.Board
open Finset Tiles
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {G : Chart}

structure Naming (B : Board P L) (G : Chart) where
  packet : Fin 3 ≃ Fin 3
  star : Fin 4 ≃ Fin 4
  zero : Cell → P
  cell : Fin 3 → Cell → L
  post : Fin 4 → Fin 3 → Fin 3 → P
  zero_inj : Function.Injective zero
  cell_inj : ∀ p, Function.Injective (cell p)
  post_inj : ∀ i p, Function.Injective (post i p)
  zeros : ∀ z, z ∈ B.Z ↔ ∃ a, zero a = z
  lines : ∀ p l, l ∈ B.grid (packet p) ↔ ∃ a, cell p a = l
  posts : ∀ i p u, u ∈ B.pool (packet p) (facing (star i) (packet p)) ↔ ∃ a, post i p a = u
  ends : ∀ p t z, zero z ∈ B.ends (cell p t) ↔ (G.atPacket p).has t z = true
  atPost : ∀ i p r t, post i p r ∈ B.posts (cell p t) ↔ axisIndex (facing i p) t = r

namespace Naming
variable (N : B.Naming G) {f : Fin 3 → Choice P L} {i : Fin 4} {s : Six}

def extra (i p) (t : Cell) := (N.post i p (row t),N.zero ((G.atPacket p).letter (facing i p) t))

omit [DecidableEq P] [DecidableEq L] in
theorem extra_inj (g : G.good = true) (i p) : Function.Injective (N.extra i p) := by
  intro t v e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact (G.atPacket p).unique (G.ok g p _) t v (N.post_inj i p a) (N.zero_inj b)

omit [DecidableEq L] in
theorem slots (g : G.good = true) (i p) (w : P × P) :
    w ∈ B.slots (N.star i) (N.packet p) ↔ ∃ t, N.extra i p t = w := by
  rw [B.mem_slots]
  constructor
  · obtain ⟨u,z⟩ := w
    rintro ⟨a,b,d⟩
    obtain ⟨r,rfl⟩ := (N.posts i p _).mp a
    obtain ⟨y,rfl⟩ := (N.zeros _).mp b
    have miss (j) (e : axisIndex (facing i p) j = r) : (G.atPacket p).has j y = false := by
      apply Bool.eq_false_iff.mpr
      intro k
      exact d ⟨_,(N.lines p _).mpr ⟨j,rfl⟩,(N.atPost i p r j).mpr e,(N.ends p j y).mpr k⟩
    obtain ⟨t,k,m⟩ := ((G.atPacket p).missing (G.ok g p _) r y).mp miss
    exact ⟨t,by rw [extra,k,m]⟩
  rintro ⟨t,rfl⟩
  refine ⟨(N.posts i p _).mpr ⟨_,rfl⟩,(N.zeros _).mpr ⟨_,rfl⟩,?_⟩
  rintro ⟨l,a,b,d⟩
  obtain ⟨j,rfl⟩ := (N.lines p l).mp a
  have miss := ((G.atPacket p).missing (G.ok g p (facing i p)) (row t)
    ((G.atPacket p).letter (facing i p) t)).mpr ⟨t,rfl,rfl⟩ j ((N.atPost _ _ _ _).mp b)
  exact Bool.noConfusion (miss.symm.trans ((N.ends _ _ _).mp d))

structure Describes (i : Fin 4) (f : Fin 3 → Choice P L) (s : Six) : Prop where
  first : ∀ p, (f (N.packet p)).1 = N.cell p (s.cell p)
  second : ∀ p, (f (N.packet p)).2 = N.extra i p (s.slot p)

omit [DecidableEq L] in
theorem describe (g : G.good = true) (a : B.Admissible (N.star i) f) :
    ∃ s, N.Describes i f s := by
  choose x hx using fun p => (N.lines p _).mp (a.line (N.packet p))
  choose y hy using fun p => (N.slots g i p _).mp (a.slot (N.packet p))
  refine ⟨⟨x 0,x 1,x 2,y 0,y 1,y 2⟩,?_,?_⟩
  · intro p
    fin_cases p
    · exact (hx 0).symm
    · exact (hx 1).symm
    exact (hx 2).symm
  intro p
  fin_cases p
  · exact (hy 0).symm
  · exact (hy 1).symm
  exact (hy 2).symm

omit [DecidableEq L] in
theorem hits (h : B.Valid) (a : B.Admissible (N.star i) f) (d : N.Describes i f s) (z) :
    G.Hits i s z := by
  obtain ⟨p,t⟩ := a.covers h ((N.zeros _).mpr ⟨z,rfl⟩)
  obtain ⟨q,rfl⟩ := N.packet.surjective p
  refine ⟨q,?_⟩
  rw [d.first,d.second] at t
  exact t.imp ((N.ends q _ z).mp) (fun e => N.zero_inj e)

omit [DecidableEq L] in
theorem avoids (a : B.Admissible (N.star i) f) (d : N.Describes i f s) :
    Chart.Avoids i s := by
  intro p e
  have k := (a.avoid (N.packet p) (N.packet p)).2
  rw [d.first,d.second] at k
  exact k ((N.atPost i p _ _).mpr e)

end Naming
end TomarPencil.Board
