import MathProofs.ATSPCore.EdgeNet

/-! One fixed Boolean instruction list covers all signed inputs and square guesses of these dimensions, even when the table has no perfect matching. -/
noncomputable section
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

def optimum (j : Branch V I b) := Hungarian.solve j.P.R j.P.U (tableOf j)

theorem valueGates : Makes (wires V I b) (matchGates n a b)
    (Set.range fun i : Lane (width n (b+1)) => fun j => packed _ (optimum j) i = true) := by
  let f := fun p : V × V × Lane (b+2) => fun j : Branch V I b =>
    packed _ (tableOf j p.1 p.2.1) p.2.2 = true
  have g : Makes (wires V I b) (setup n a b) (Set.range f) := by
    have t := make f (fun p => entry p.1 p.2.1 p.2.2)
    simpa only [Lane,setup,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] using t
  have d : Data (wires V I b ∪ Set.range f) (b+1) tableOf
      (fun j => j.P.R) (fun j => j.P.U) := by
    refine ⟨fun u => .inl (rowPort u),fun v => .inl (colPort v),fun u v => ⟨?_,?_⟩⟩
    · exact fun j => fit_of_bound (pricedAll j u (mem_univ _) v (mem_univ _))
    exact fun i => .inr ⟨(u,v,i),rfl⟩
  exact g.both.trans (tableSolve d pricedAll Branch.square)

abbrev Matcher (V I : Type) [Fintype V] (b : ℕ) :=
  Net (Port V I b) (Lane (width (Fintype.card V) (b+1)))

theorem matching_resources (V I : Type) [Fintype V] [Fintype I] (b : ℕ) :
    ∃ c : Matcher V I b, c.ops.length ≤ matchGates (Fintype.card V) (Fintype.card I) b ∧
      ∀ j : Branch V I b,
        let t := matchFee (Fintype.card V) (Fintype.card I) b
        Models (fire c (pins j)) (optimum j) t t := by
  obtain ⟨c,h,g⟩ := compile (pins (V := V) (I := I) (b := b))
    (fun j i => packed (width (Fintype.card V) (b+1)) (optimum j) i = true) valueGates
  refine ⟨c,h,fun j => ?_⟩
  dsimp only
  rw [fire_exact]
  have count : Fintype.card (Lane (width (Fintype.card V) (b+1))) =
      width (Fintype.card V) (b+1)+2 := by simp [Lane]
  have le := Nat.add_le_add h count.le
  exact ⟨funext fun i => Bool.eq_iff_iff.mpr (g j i),
    output_safe (pricedAll j) j.square,le,le⟩

end ATSPCore.Chip
