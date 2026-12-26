import MathProofs.ATSPCore.EdgeNet

/-! One fixed Boolean instruction list covers all signed inputs and square guesses of these dimensions, even when the table has no perfect matching. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def setup (n a b : ℕ) := n*(n*(b+4))*entryFee a b
def matchGates (n a b : ℕ) := setup n a b + fees n (width n (b+1))
def matchFee (n a b : ℕ) := matchGates n a b + (width n (b+1)+2)

variable {I : Type} [Fintype V] [Fintype I]
local notation "a" => Fintype.card I
local notation "n" => Fintype.card V

noncomputable def optimum (j : Branch V I b) := Hungarian.solve j.P.R j.P.U (tableOf j)

abbrev Matcher (V I : Type) [Fintype V] (b : ℕ) :=
  Net (Port V I b) (Lane (width (Fintype.card V) (b+1)))

variable [Emit.Enum V] [Emit.Enum I] [DecidableEq V] [DecidableEq I]

/-- The matcher for the label and port orders of `Enum`. It stores the table of cheapest
available charges and runs the padded Hungarian schedule on it. -/
def matchProgram (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b : ℕ) :
    Makes (wires V I b) (matchGates (Fintype.card V) (Fintype.card I) b)
      (Bank.of fun i : Lane (width (Fintype.card V) (b+1)) => fun j =>
        packed _ (optimum j) i = true) :=
  let g := (make (fun p : V × V × Lane (b+2) => fun j : Branch V I b =>
      packed _ (tableOf j p.1 p.2.1) p.2.2 = true) fun p => entry p.1 p.2.1 p.2.2).mono
    (le_of_eq (by simp only [Lane,setup,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]))
  let d : Data (wires V I b ∪ Bank.of fun p : V × V × Lane (b+2) => fun j : Branch V I b =>
      packed _ (tableOf j p.1 p.2.1) p.2.2 = true) (b+1) tableOf
      (fun j => j.P.R) (fun j => j.P.U) :=
    ⟨fun u => Into.left (rowPort u),fun v => Into.left (colPort v),fun u v =>
      ⟨fun j => fit_of_bound (pricedAll j u (mem_univ _) v (mem_univ _)),
       fun i => ⟨.inr (u,v,i),rfl⟩⟩⟩
  g.both.trans (tableSolve d pricedAll Branch.square)

/-- The signed matcher, generated from the label and port orders of `Enum`. -/
def matchNet (V I : Type) [Fintype V] [Fintype I] [Emit.Enum V] [Emit.Enum I]
    [DecidableEq V] [DecidableEq I] (b : ℕ) : Matcher V I b :=
  (matchProgram V I b).net

theorem match_size : (matchNet V I b).ops.length ≤ matchGates n a b :=
  (matchProgram V I b).size

theorem match_program (j : Branch V I b) :
    let t := matchFee n a b
    Models (fire (matchNet V I b) (pins j)) (optimum j) t t := by
  dsimp only
  rw [fire_exact]
  have count : Fintype.card (Lane (width n (b+1))) = width n (b+1)+2 := by simp [Lane]
  have le := Nat.add_le_add (match_size (V := V) (I := I) (b := b)) count.le
  exact ⟨funext fun i => Bool.eq_iff_iff.mpr ((matchProgram V I b).compiled j i),
    output_safe (pricedAll j) j.square,le,le⟩

end ATSPCore.Chip
