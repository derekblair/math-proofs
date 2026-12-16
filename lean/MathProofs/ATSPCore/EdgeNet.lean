import MathProofs.ATSPCore.EdgeTests

/-! Select the cheapest enabled option for each entry, with a separate missing flag. -/
namespace ATSPCore.Chip
open Finset Circuit
open scoped Classical
variable {X V : Type} {G H : Bank X} {b B k : ℕ} {s : X → State V}
  {w : X → Hungarian.Table V} {R U : X → Finset V}

def entryFee (a b : ℕ) :=
  (a+1+1)*(electionCost (a+1) 8 (lowerFee b) + (offerFee b+1) + 2)+1

variable {I : Type}

def quoteBit (u v : V) (p : Option (Option I)) (i : Lane (b+2)) :
    Has (wires V I b) (offerFee b+1)
      (fun j => packed (b+2) (p.map (j.N.charge u v)) i = true) := by
  cases p with
  | none => exact (Has.lit _ (packed (b+2) none i = true)).mono (by omega)
  | some o =>
    cases i with
    | none => exact (Has.lit _ (true = true)).mono (by omega)
    | some i =>
      have h := priceBits (b := b) u v o i (by omega)
      exact (h.mono (Nat.le_succ _)).convert (by simp [packed])

variable [Fintype I]
local notation "a" => Fintype.card I

noncomputable def tableOf (j : Branch V I b) := edgeCost j.N j.P j.A j.locked j.opt j.tgt

variable [Emit.Enum I] [DecidableEq I]

/-- The cheapest enabled option, ties broken by the port order of `Enum`. -/
noncomputable def chosen (j : Branch V I b) (u v : V) :=
  elect (ok j u v) (j.N.charge u v)

theorem oneEntry (j : Branch V I b) (u v : V) :
    (chosen j u v).map (j.N.charge u v) = tableOf j u v := by
  apply Stream.ext_cost
  intro z
  rw [tableOf,edge_iff]
  cases h : chosen j u v with
  | none =>
    have no := (vacant ..).mp h
    exact iff_of_false (by simp [Word.Le]) (fun ⟨o,g,_⟩ => no ⟨o,g⟩)
  | some o =>
    have g := (elected ..).mp h
    simp only [Option.map_some,Word.Le,Option.some.injEq,exists_eq_left']
    exact ⟨fun le => ⟨o,g.1,le⟩,fun ⟨p,hp,le⟩ => (g.2 p hp).1.trans le⟩

def entry (u v : V) (i : Lane (b+2)) :
    Has (wires V I b) (entryFee a b) (fun j => packed (b+2) (tableOf j u v) i = true) := by
  have test := election (G := wires V I b) (fun j => ok j u v) (fun j => j.N.charge u v)
    (enabled u v) (cheaper u v)
  have g := dispatch_bit (fun j => chosen j u v)
    (fun p j => packed (b+2) (p.map (j.N.charge u v)) i = true) test (fun p => quoteBit u v p i)
  simp only [Fintype.card_option] at g
  exact g.convert (by simp [oneEntry])

lemma pricedAll [Fintype V] (j : Branch V I b) :
    Hungarian.Priced univ univ (tableOf j) (2^(b+1)) := by
  intro u _ v _
  unfold Hungarian.cost
  rw [← oneEntry]
  cases chosen j u v with
  | none => simp
  | some o =>
    rw [pow_succ,mul_comm]
    exact charge_bound j.rate u v o

end ATSPCore.Chip
