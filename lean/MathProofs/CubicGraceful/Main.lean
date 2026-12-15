import MathProofs.CubicGraceful.Small
import MathProofs.CubicGraceful.Twelve
import MathProofs.CubicGraceful.Fourteen
import MathProofs.CubicGraceful.Sixteen
import MathProofs.CubicGraceful.Eighteen
import MathProofs.CubicGraceful.Twenty

/-! Graceful labelings on arbitrary finite vertex types through order twenty. -/
namespace CubicGraceful
open SimpleGraph

theorem small (n : ℕ) (bound : n ≤ 10) : AtOrder n := by
  classical
  intro G conn hc
  obtain ⟨v⟩ := conn.nonempty
  have h : 3 < n := by
    have deg := hc v
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree] at deg
    simpa [deg] using G.degree_lt_card_verts v
  have := degree_count hc
  have cases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact order4 G conn hc
  · exact order6 G conn hc
  · exact order8 G conn hc
  · exact order10 G conn hc

variable {V : Type*} [Finite V] {G : SimpleGraph V}

theorem of_atOrder (conn : G.Connected) (hc : Cubic G) (h : AtOrder (Nat.card V)) :
    Graceful G := by
  let := Fintype.ofFinite V
  let e := G.overFinIso (Nat.card_eq_fintype_card (α := V)).symm
  exact Graceful.of_iso e (h _ (e.connected_iff.mp conn) (Cubic.of_iso e.symm hc))

/-- Complete kernel enumeration, including all finite vertex types. -/
theorem through10 (conn : G.Connected) (hc : Cubic G) (bound : Nat.card V ≤ 10) :
    Graceful G := of_atOrder conn hc (small _ bound)

theorem through12 (conn : G.Connected) (hc : Cubic G) (bound : Nat.card V ≤ 12) :
    Graceful G := by
  by_cases h : Nat.card V ≤ 10
  · exact through10 conn hc h
  apply of_atOrder conn hc
  generalize hn : Nat.card V = n at *
  intro H con cub
  have := degree_count cub
  have eq : n = 12 := by omega
  clear hn
  subst n
  exact order12 H con cub

theorem through14 (conn : G.Connected) (hc : Cubic G) (bound : Nat.card V ≤ 14) :
    Graceful G := by
  by_cases h : Nat.card V ≤ 12
  · exact through12 conn hc h
  apply of_atOrder conn hc
  generalize hn : Nat.card V = n at *
  intro H con cub
  have := degree_count cub
  have eq : n = 14 := by omega
  subst n
  exact census14.atOrder H con cub

theorem through16 (conn : G.Connected) (hc : Cubic G) (bound : Nat.card V ≤ 16) :
    Graceful G := by
  by_cases h : Nat.card V ≤ 14
  · exact through14 conn hc h
  apply of_atOrder conn hc
  generalize hn : Nat.card V = n at *
  intro H con cub
  have := degree_count cub
  have eq : n = 16 := by omega
  subst n
  exact census16.atOrder H con cub

theorem through18 (conn : G.Connected) (hc : Cubic G) (bound : Nat.card V ≤ 18) :
    Graceful G := by
  by_cases h : Nat.card V ≤ 16
  · exact through16 conn hc h
  apply of_atOrder conn hc
  generalize hn : Nat.card V = n at *
  intro H con cub
  have := degree_count cub
  have eq : n = 18 := by omega
  subst n
  exact census18.atOrder H con cub

/-- Separate the general reduction from the finite census proofs. -/
theorem through20_of_censuses
    (h14 : Census 14 509 19491385914000)
    (h16 : Census 16 4060 50233275604512000)
    (h18 : Census 18 41301 187663723374359232000)
    (h20 : Census 20 510489 975937986889287117696000)
    (conn : G.Connected) (hc : Cubic G) (bound : Nat.card V ≤ 20) : Graceful G := by
  apply of_atOrder conn hc
  generalize hn : Nat.card V = n at *
  by_cases h : n ≤ 10
  · exact small n h
  intro H con cub
  have := degree_count cub
  have cases : n = 12 ∨ n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact order12 H con cub
  · exact h14.atOrder H con cub
  · exact h16.atOrder H con cub
  · exact h18.atOrder H con cub
  · exact h20.atOrder H con cub

/-- Every finite connected simple cubic graph on at most twenty vertices
has a graceful labeling. -/
theorem through20 (conn : G.Connected) (hc : Cubic G) (bound : Nat.card V ≤ 20) :
    Graceful G :=
  through20_of_censuses census14 census16 census18 census20 conn hc bound

end CubicGraceful
