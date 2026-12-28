import URMForestJoin
import URMClassProjection
import URMPinTransport

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
open RowJoin URMChoice URMSignedRank.Fiber
open URMForestLift.Reduction.Output (Entry)
variable {b n k m j : ℕ} (s : Row b n m) (t : Row b k j) (c : ↥(orders s t))

/-- Count distinct pins after canonicalization of the circuit output.
The number of slots, and hence the number of inactive zeros, need
not agree with the number of visible values. -/
theorem trial_loss {z : Entry b} (hz : (joinTrial s t c).value = some z) :
    pinCount (Program.key z.2.2.1).2.2 ≤ (codeChain s t c).length ∧
    z.2.2.2 = (-1 : ℤ)^((codeChain s t c).length - pinCount (Program.key z.2.2.1).2.2) := by
  rw [joinTrial_eq] at hz
  simp only [Program.key,canonical_count]
  exact combine_loss s t c hz

theorem trial_mass {A B : Type} (p : A → Option ℕ) (q : B → Option ℕ)
    (l : List A) (r : List B)
    (hl : l.filterMap p = restrictL (codeChain s t c))
    (hr : r.filterMap q = restrictR (codeChain s t c))
    {z : Entry b} (hz : (joinTrial s t c).value = some z) :
    ((weave l r).map (cellSign p q (codeChain s t c) (pinCount (Program.key z.2.2.1).2.2))).sum =
      (-1 : ℤ)^(free (l.map (sees p))) * (-1 : ℤ)^(free (r.map (sees q))) * z.2.2.2 := by
  rw [joinTrial_eq] at hz
  simp only [Program.key,canonical_count]
  exact projected_mass s t c p q l r hl hr hz

/-- An independent specification for the coefficient of each trial.
Use only the merged length and the final key, ignoring the sign wire. -/
def recount (R : Type) [CommRing R] : Option (State b × Value R) :=
  (joinTrial s t c).value.map fun z =>
    let u := Program.key z.2.2.1
    let d := (codeChain s t c).length - pinCount u.2.2
    (u,0,↑((-1 : ℤ)^d))

theorem recount_eq (R : Type) [CommRing R] :
    recount s t c R = (RowJoin.combine s t c).map (Program.finish 0 (1 : R)) := by
  have eq : (joinTrial s t c).value = RowJoin.combine s t c := by rw [joinTrial_eq] <;> rfl
  rw [recount,← eq]
  cases h : (joinTrial s t c).value with
  | none => rfl
  | some z =>
    simp only [Option.map_some,Program.finish,(trial_loss s t c h).2,mul_one]

/-- The ordered list equality retains repeated successful keys,
including equal keys produced with different losses. -/
theorem recount_join (R : Type) [CommRing R] (u v : State b) :
    ((joinCodes u.2.2 v.2.2).filterMap fun i => recount u.2.2 v.2.2 i R) =
      Program.join (R := R) u v := by
  unfold Program.join
  induction (joinCodes u.2.2 v.2.2) with
  | nil => rfl
  | cons i rest ih =>
    cases e : RowJoin.combine u.2.2 v.2.2 i <;>
      simp only [List.filterMap_cons,recount_eq u.2.2 v.2.2 i R,e,Option.map_none,
        Option.map_some,List.map_cons,ih]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.trial_loss
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.trial_mass
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_join
