import Std

namespace CleanCycleCertificate

def FirstShell (E : Nat → Nat → Prop) (ring : List Nat) (v : Nat) : Prop :=
  v ∉ ring ∧ ∃ u ∈ ring, E u v

def SecondShell (E : Nat → Nat → Prop) (ring : List Nat) (v : Nat) : Prop :=
  v ∉ ring ∧ ¬ FirstShell E ring v ∧ ∃ u, FirstShell E ring u ∧ E u v

/-- Only vertices with a complete neighbor certificate can be ruled out.
Unknown ports remain in the candidate list even with no observed edge. -/
def mayReach (wing : List Nat) (cert : Nat → Option (List Nat)) (p : Nat) : Bool :=
  match cert p with
  | none => true
  | some ns => ns.any (fun u => decide (u ∈ wing))

def candidates (ports wing : List Nat) (cert : Nat → Option (List Nat)) : List Nat :=
  ports.filter (mayReach wing cert)

/-- Saturation gives the forward implication: all neighbors outside the
cycle appear in the wing roster. The given wing attachment edges give the
reverse implication. Neither implication uses unspecified edges. -/
theorem exact_first_shell (E : Nat → Nat → Prop) (ring wing : List Nat)
    (sat : ∀ u ∈ ring, ∀ v, E u v → v ∈ ring ∨ v ∈ wing)
    (attach : ∀ v ∈ wing, v ∉ ring ∧ ∃ u ∈ ring, E u v) :
    ∀ v, FirstShell E ring v ↔ v ∈ wing := by
  intro v
  constructor
  · rintro ⟨outside,u,hu,edge⟩
    rcases sat u hu v edge with h | h
    · exact False.elim (outside h)
    · exact h
  · exact attach v

/-- Readable input for a saturated cubic ring. Other vertices are not
required to be cubic. For a six-cycle the caller supplies its six rows. -/
def AtMostThree (E : Nat → Nat → Prop) (u : Nat) : Prop :=
  ∀ a b c d : Nat, E u a → E u b → E u c → E u d →
    a=b ∨ a=c ∨ b=c ∨ d=a ∨ d=b ∨ d=c

theorem saturated_rows (E : Nat → Nat → Prop) (ring wing : List Nat)
    (cap : ∀ u ∈ ring, AtMostThree E u)
    (rows : ∀ u ∈ ring, ∃ a b c,
      a ∈ ring ∧ b ∈ ring ∧ c ∈ wing ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ E u a ∧ E u b ∧ E u c) :
    ∀ u ∈ ring, ∀ v, E u v → v ∈ ring ∨ v ∈ wing := by
  intro u hu v hv
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,ea,eb,ec⟩ := rows u hu
  rcases cap u hu a b c v ea eb ec hv with h | h | h | h | h | h
  · exact False.elim (hab h)
  · exact False.elim (hac h)
  · exact False.elim (hbc h)
  · subst v; exact Or.inl ha
  · subst v; exact Or.inl hb
  · subst v; exact Or.inr hc

/-- A clean-cycle transfer certificate is sound for every completion of
the abstract adjacency relation satisfying the stated local facts.
The result asserts containment, not that all retained candidates occur. -/
theorem safe_transfer (E : Nat → Nat → Prop) (ring wing ports : List Nat)
    (cert : Nat → Option (List Nat))
    (symm : ∀ u v, E u v → E v u)
    (sat : ∀ u ∈ ring, ∀ v, E u v → v ∈ ring ∨ v ∈ wing)
    (attach : ∀ v ∈ wing, v ∉ ring ∧ ∃ u ∈ ring, E u v)
    (disjoint : ∀ p ∈ ports, p ∉ ring ∧ p ∉ wing)
    (complete : ∀ p ns, cert p = some ns → ∀ u, E p u ↔ u ∈ ns) :
    (∀ p ∈ ports, p ∉ ring ∧ ¬ FirstShell E ring p) ∧
    (∀ p ∈ ports, SecondShell E ring p → p ∈ candidates ports wing cert) := by
  have exactWing := exact_first_shell E ring wing sat attach
  constructor
  · intro p hp
    exact ⟨(disjoint p hp).1,fun h => (disjoint p hp).2 ((exactWing p).mp h)⟩
  · intro p hp hs
    apply List.mem_filter.mpr
    refine ⟨hp,?_⟩
    rcases hs with ⟨_,_,u,hu,edge⟩
    have uw := (exactWing u).mp hu
    cases hcert : cert p with
    | none => simp [mayReach,hcert]
    | some ns =>
      have un := (complete p ns hcert u).mp (symm u p edge)
      simp only [mayReach,hcert]
      exact List.any_eq_true.mpr ⟨u,un,decide_eq_true_eq.mpr uw⟩

/-- A separately checked roster may overapproximate the computed roster. -/
theorem safe_report (E : Nat → Nat → Prop) (ring wing ports claimed : List Nat)
    (cert : Nat → Option (List Nat))
    (symm : ∀ u v, E u v → E v u)
    (sat : ∀ u ∈ ring, ∀ v, E u v → v ∈ ring ∨ v ∈ wing)
    (attach : ∀ v ∈ wing, v ∉ ring ∧ ∃ u ∈ ring, E u v)
    (disjoint : ∀ p ∈ ports, p ∉ ring ∧ p ∉ wing)
    (complete : ∀ p ns, cert p = some ns → ∀ u, E p u ↔ u ∈ ns)
    (check : (candidates ports wing cert).all (fun p => decide (p ∈ claimed)) = true) :
    (∀ p ∈ ports, p ∉ ring ∧ ¬ FirstShell E ring p) ∧
    (∀ p ∈ ports, SecondShell E ring p → p ∈ claimed) := by
  obtain ⟨clean,safe⟩ := safe_transfer E ring wing ports cert symm sat attach disjoint complete
  refine ⟨clean,?_⟩
  intro p hp hs
  exact decide_eq_true_eq.mp (List.all_eq_true.mp check p (safe p hp hs))

/-- The order-57 filter is independently inspectable. The two incomplete
ports are intentionally retained; the only removed port has both named
neighbors outside the exact first shell. -/
def order57partial (p : Nat) : Option (List Nat) :=
  if p = 18 then some [10,20] else none

theorem order57_roster :
    candidates [15,16,18] [5,7,8,4,17,12] order57partial = [15,16] := by decide

#print axioms saturated_rows
#print axioms safe_transfer
#print axioms safe_report
#print axioms order57_roster
end CleanCycleCertificate
