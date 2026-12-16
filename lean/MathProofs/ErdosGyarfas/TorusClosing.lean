import Lean

namespace TorusClosing

/-- Each square contributes one unit of negative half-excess. Every face
longer than a hexagon contributes its positive half-excess to xs. Faces of
length six are omitted. -/
theorem excess_patterns (s : Nat) (xs : List Nat)
    (hs : s ≤ 2) (hb : xs.sum = s) (hp : ∀ x ∈ xs, 0 < x) :
    (s = 0 ∧ xs = []) ∨ (s = 1 ∧ xs = [1]) ∨
    (s = 2 ∧ (xs = [2] ∨ xs = [1, 1])) := by
  cases xs with
  | nil =>
    exact Or.inl ⟨by simpa using hb.symm, rfl⟩
  | cons a xs =>
    have ha := hp a (by simp)
    change a + xs.sum = s at hb
    cases xs with
    | nil =>
      change a + 0 = s at hb
      by_cases h : a = 1
      · exact Or.inr (Or.inl ⟨by omega, by simp [h]⟩)
      · have h2 : a = 2 := by omega
        exact Or.inr (Or.inr ⟨by omega, Or.inl (by simp [h2])⟩)
    | cons b xs =>
      have hb' := hp b (by simp)
      change a + (b + xs.sum) = s at hb
      cases xs with
      | nil =>
        have h1 : a = 1 := by omega
        have h2 : b = 1 := by omega
        exact Or.inr (Or.inr ⟨by omega, Or.inr (by simp [h1, h2])⟩)
      | cons c xs =>
        have hc := hp c (by simp)
        change a + (b + (c + xs.sum)) = s at hb
        omega

/-- A degree-three cellular torus map has total facial length six times
the number of faces: arithmetic step after Euler and incidence counting. -/
theorem torus_incidence {v e f : Nat} (hEuler : v + f = e)
    (hCubic : 3 * v = 2 * e) : 2 * e = 6 * f := by omega

/-- Bind the incidence identity to the positive-excess classification.
The facial length identity here is written without subtraction:
adding two per square and removing two per unit of positive half-excess
would give six per face. -/
theorem torus_face_patterns {v e f s : Nat} {xs : List Nat}
    (hEuler : v + f = e) (hCubic : 3 * v = 2 * e)
    (hLengths : 2 * e + 2 * s = 6 * f + 2 * xs.sum)
    (hs : s ≤ 2) (hp : ∀ x ∈ xs, 0 < x) :
    (s = 0 ∧ xs = []) ∨ (s = 1 ∧ xs = [1]) ∨
    (s = 2 ∧ (xs = [2] ∨ xs = [1, 1])) :=
  excess_patterns s xs hs (by have := torus_incidence hEuler hCubic; omega) hp

/-- Exactly one equality with the two neighbors, at every wedge, is impossible. -/
theorem six_wedge_signs (a b c d e f : Bool) :
    ¬ (((a == f) != (a == b)) && ((b == a) != (b == c)) &&
       ((c == b) != (c == d)) && ((d == c) != (d == e)) &&
       ((e == d) != (e == f)) && ((f == e) != (f == a))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def Along {V : Type} (adj : V → V → Prop) : V → List V → Prop
  | _, [] => True
  | x, y :: ys => adj x y ∧ Along adj y ys

def HasCycle {V : Type} (adj : V → V → Prop) (n : Nat) : Prop :=
  ∃ (x : V) (ys : List V), (x :: ys).length = n ∧ (x :: ys).Nodup ∧
    Along adj x (ys ++ [x])

/-- Same pairing: the first length-three middle arc plus its matching
edge gives a square in the induced subgraph away from the hubs. -/
theorem decagon_same {V : Type} (adj : V → V → Prop)
    (a p q x : V) (h : [a,p,q,x].Nodup)
    (h₁ : adj a p) (h₂ : adj p q) (h₃ : adj q x) (h₄ : adj x a) :
    HasCycle adj 4 :=
  ⟨a, [p,q,x], rfl, h, h₁, h₂, h₃, h₄, trivial⟩

/-- Crossed pairing: both middle arcs and the two matching edges give
an octagon in the induced subgraph away from the hubs. -/
theorem decagon_crossed {V : Type} (adj : V → V → Prop)
    (a p q y b r s x : V) (h : [a,p,q,y,b,r,s,x].Nodup)
    (h₁ : adj a p) (h₂ : adj p q) (h₃ : adj q y) (h₄ : adj y b)
    (h₅ : adj b r) (h₆ : adj r s) (h₇ : adj s x) (h₈ : adj x a) :
    HasCycle adj 8 :=
  ⟨a, [p,q,y,b,r,s,x], rfl, h, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, trivial⟩

/-- Restrict a graph to vertices outside the two distinguished hubs. -/
abbrev OffHub {V : Type} (z u : V) := {v : V // v ≠ z ∧ v ≠ u}

def offHubAdj {V : Type} (adj : V → V → Prop) (z u : V) :
    OffHub z u → OffHub z u → Prop :=
  fun v w => adj v.val w.val

/-- The two possible middle-arc pairings of the decagon. All vertices are
already restricted to the off-hub induced subgraph. The paired edges are
oriented in the direction in which the resulting cycle uses them. -/
inductive DecagonPairing {V : Type} (adj : V → V → Prop)
    (a p q x b r s y : V) : Prop where
  | same (hqx : adj q x) (hsy : adj s y)
      (hn : [a,p,q,x].Nodup)
  | crossed (hqy : adj q y) (hsx : adj s x)
      (hn : [a,p,q,y,b,r,s,x].Nodup)

theorem decagon_offHub {V : Type} {z u : V} (adj : V → V → Prop)
    (a p q x b r s y : OffHub z u)
    (hap : adj a.val p.val) (hpq : adj p.val q.val)
    (hbr : adj b.val r.val) (hrs : adj r.val s.val)
    (hxa : adj x.val a.val) (hyb : adj y.val b.val)
    (hPair : DecagonPairing (offHubAdj adj z u) a p q x b r s y) :
    HasCycle (offHubAdj adj z u) 4 ∨ HasCycle (offHubAdj adj z u) 8 := by
  cases hPair with
  | same hqx _ hn =>
      exact Or.inl (decagon_same (offHubAdj adj z u) a p q x hn hap hpq hqx hxa)
  | crossed hqy hsx hn =>
      exact Or.inr (decagon_crossed (offHubAdj adj z u) a p q y b r s x
        hn hap hpq hqy hyb hbr hrs hsx hxa)

#print axioms torus_face_patterns
#print axioms decagon_offHub
#print axioms torus_incidence
#print axioms excess_patterns
#print axioms six_wedge_signs
#print axioms decagon_same
#print axioms decagon_crossed

end TorusClosing
