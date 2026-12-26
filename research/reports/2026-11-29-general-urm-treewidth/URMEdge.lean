import URMForget

namespace URMForestLift.Reduction.Summary.Bits.Edge
open Finset RowJoin

variable {b n m : ℕ} (s : Row b n m) (x y : Fin b) (take : Bool)

def appendOne {T : Type} (f : Fin m → T) (z : T) (i : Fin (m+1)) : T :=
  Sum.elim f (fun _ : Fin 1 => z) (finSumFinEquiv.symm i)

def place (v : Vertex b n) : V b n 0 := embed b n 0 (v.map id Sum.inl)

def pairs : Fin (m+1) → V b n 0 × V b n 0 :=
  appendOne (fun e => Prod.map place place (s.2.2.1 e))
    (embed b n 0 (.inl x),embed b n 0 (.inl y))

def scores : Fin (m+1) → ℕ ×ₗ Bool :=
  appendOne (segment s) (toLex (min (vertexRank s x) (vertexRank s y),!take))

def covered (i : Fin b) := s.2.1 i || (take && decide (i = x ∨ i = y))

abbrev Active := s.1 x = true ∧ s.1 y = true

abbrev Permitted := take = true →
  s.2.1 x = false ∧ s.2.1 y = false ∧ vertexRank s x = vertexRank s y

abbrev Safe := ∀ i, (ofLex (scores s x y take i)).2 = false →
  i ∈ accepted (pairs s x y) (scores s x y take) (fun e => e ∈ (univ : Finset (Fin (m+1))))

/-- A forbidden matching edge is still scanned when active. The caller
applies the objective and the minus sign for choosing the new edge. -/
def branch : Option (Output.Entry b) :=
  if Active s x y then
    if Permitted s x y take then
      scanSlots s.1 (covered s x y take) (onBag 0 (vertexRank s))
        (scores s x y take) (pairs s x y) (terminals n 0 s.1)
    else none
  else if take then none else some ⟨n,m,s,1⟩

theorem inactive (h : ¬Active s x y) :
    branch s x y take = if take then none else some ⟨n,m,s,1⟩ := by
  rw [branch,if_neg h]

theorem active_iff (h : Active s x y) :
    (branch s x y take).isSome = true ↔ Permitted s x y take ∧ Safe s x y take := by
  rw [branch,if_pos h]
  split
  next ok => rw [scanSlots_iff,and_iff_right ok]
  next bad => simp [bad]

theorem score_new :
    scores s x y take (finSumFinEquiv (.inr 0 : Fin m ⊕ Fin 1)) =
      toLex (min (vertexRank s x) (vertexRank s y),!take) := by
  simp [scores,appendOne]

theorem score_old (e : Fin m) :
    scores s x y take (finSumFinEquiv (.inl e : Fin m ⊕ Fin 1)) = segment s e := by
  simp [scores,appendOne]

theorem cover_exact (i : Fin b) : covered s x y take i = true ↔
    s.2.1 i = true ∨ take = true ∧ (i = x ∨ i = y) := by
  simp [covered]

theorem proper (hs : Clean s) (hn : n ≤ 3*b) (hm : m ≤ 3*b)
    {z} (hz : branch s x y take = some z) : Output.Proper z := by
  unfold branch at hz
  split at hz
  next active =>
    split at hz
    · refine scanSlots_proper _ _ _ _ _ _ ?_ ?_ hz
      · intro i hi
        have ne : i ≠ x := by rintro rfl; simp [Active,hi] at active
        have nf : i ≠ y := by rintro rfl; simp [Active,hi] at active
        simp [covered,ne,nf,(hs.unused i hi).1]
      · intro i
        unfold pairs appendOne
        cases (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ _).symm i with
        | inl e =>
          exact clean_map s hs place (Allowed s.1)
            (fun j hj => (allowed_bag _ _).mpr hj) (fun _ => allowed_private _ _) e
        | inr _ =>
          exact ⟨(allowed_bag _ _).mpr active.1,(allowed_bag _ _).mpr active.2⟩
    · contradiction
  next =>
    split at hz
    · contradiction
    · cases hz
      exact ⟨hs,hn,hm⟩

end URMForestLift.Reduction.Summary.Bits.Edge
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.inactive
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.active_iff
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.score_new
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.score_old
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.cover_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Edge.proper
