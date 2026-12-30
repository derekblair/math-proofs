import URMPostorderSeeds
import URMSearchCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
variable {b : ℕ}

/-- Count order assignments before filtering. Every mask combination
gets two trials at an edge, even if both branches are disabled. -/
def seedVisits (u v : State b) : Kind b → ℕ
  | .inl _ => 1
  | .inr (.inl _) => introVisits u.2.2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 2
  | .inr (.inr (.inr (.inr _))) => joinVisits u.2.2 v.2.2

theorem seedVisits_le (k : Kind b) (u v : State b) (hu : Good u) (hv : Good v) :
    seedVisits u v k ≤ branches b := by
  have one := le_trans (by decide : 1 ≤ 2) (two_branches b)
  rcases k with _|x|x|⟨x,y,r,a⟩|s
  · exact one
  · exact introVisits_le _ hu.2.2.1
  · exact one
  · exact two_branches b
  · exact joinVisits_le u.2.2 v.2.2 hu.2.2.1 hv.2.2.1

/-- Cut assignments in the forest check, including candidates which
are subsequently rejected. The dimension bounds precede the test. -/
def screening (b : ℕ) : Option (Candidates b) → ℕ
  | none => 0
  | some c => c.2.1.val * Fintype.card (Vertex b c.1.val → Bool)

theorem screening_le (x : Option (Candidates b)) : screening b x ≤ cutLimit b := by
  cases x with
  | none => exact Nat.zero_le _
  | some c =>
    rw [screening,Fintype.card_fun,Fintype.card_bool]
    have eq : Fintype.card (Vertex b c.1.val) = b + c.1.val := by simp [Vertex]
    rw [eq,cutLimit]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

/-- One allowance for the candidate and its cut domain, and one key
search at the dimensions of the actual sanitized output. -/
def lookupLimit (b : ℕ) := 1 + cutLimit b + keyLimit b
def rowLimit (b : ℕ) := branches b * lookupLimit b

def resolutionTrials (i : Address b) :=
  1 + screening b (readCandidate i) + keyTrials (resolve i)

theorem resolution_le (i : Address b) : resolutionTrials i ≤ lookupLimit b :=
  Nat.add_le_add (Nat.add_le_add_left (screening_le _) _) (key_bound _ ((directory b).good i))

/-- Reserve one full cut scan per trial, as in scan_domains. The key
searches use the actual list, with multiplicity and before padding. -/
def seedTrials (k : Kind b) (u v : State b) :=
  seedVisits u v k * (1 + cutLimit b) + charge (seeds u v k) keyTrials

theorem seedTrials_le (k : Kind b) (u v : State b) (hu : Good u) (hv : Good v) :
    seedTrials k u v ≤ rowLimit b := by
  obtain ⟨sound,len⟩ := seeds_ok k u v hu hv
  rw [seedTrials,rowLimit,lookupLimit,mul_add (branches b)]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (seedVisits_le k u v hu hv))
    ((charge_le _ _ _ sound key_bound).trans (Nat.mul_le_mul_right _ len))

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seedVisits_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.screening_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.resolution_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seedTrials_le
