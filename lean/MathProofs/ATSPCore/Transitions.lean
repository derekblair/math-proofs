import MathProofs.ATSPCore.RouteTable

/-! Compile a transition table and charge the lifetime of its output.
The static ports enumerate two state indices, a label and a lane. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset Packing
open scoped Classical
variable {V I : Type} [Fintype V] {b B : ℕ}

abbrev Place (P : Parts V) := State P.exits.toList P.letters
abbrev Cell (P : Parts V) (B : ℕ) := Place P × V × Place P × Lane B
abbrev Builder (P : Parts V) (b B : ℕ) := Net (RoadPort V b) (Cell P B)

def cells (n B : ℕ) := (n+1)*(n+1)*(n*((n+1)*(n+1)*(B+2)))
def setupTicks (n B : ℕ) := cells n B * writeStep n + cells n B

local notation "n" => Fintype.card V

theorem table_size (P : Parts V) (B : ℕ) : Fintype.card (Cell P B) ≤ cells n B := by
  simp only [Cell,Lane,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  exact Nat.mul_le_mul (state_limit P) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (state_limit P)))

def fill (P : Parts V) (B : ℕ) (d : Roads V I b) (i : Cell P B) :=
  encodeStep B (step d.N P.sinks d.pins) i.1 i.2.1 i.2.2.1 i.2.2.2

def Builds (I : Type) {P : Parts V} (c : Builder P b B) :=
  ∀ d : Roads V I b,
    let r := fire c (roadInput d)
    r.value = fill P B d ∧ r.ticks ≤ setupTicks n B ∧ r.peak ≤ setupTicks n B

theorem build_table (I : Type) (P : Parts V) (b B : ℕ) :
    ∃ c : Builder P b B, Builds I c := by
  let out := fun d : Roads V I b => fun i => fill P B d i = true
  have h (i : Cell P B) : Has (roadBank V I b) (writeStep n) (fun d => out d i) :=
    transitionBit P.sinks i.1 i.2.1 i.2.2.1 i.2.2.2
  obtain ⟨c,e,g⟩ := compile roadInput out (make _ h)
  have t := table_size P B
  have le := Nat.add_le_add (e.trans (Nat.mul_le_mul_right _ t)) t
  refine ⟨c,fun d => ?_⟩
  dsimp only
  rw [fire_exact]
  exact ⟨funext fun i => Bool.eq_iff_iff.mpr (g d i),le,le⟩

end ATSPCore.Circuit
