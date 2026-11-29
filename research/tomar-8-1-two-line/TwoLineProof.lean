import WitnessData

namespace TwoLine

abbrev block (b : Bd) : Triple := tris.getD b.val (0,0,0)
abbrev label (a : Role) : Vec := labels.getD a.val (0,0,0)
abbrev normal (l : Two) : Vec := axes.getD l.val (0,0,0)
abbrev origin (b : Bd) : Role := Fin.ofNat 13 (b.val / 9)
abbrev dot (a b : Vec) : Fin 3 := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
abbrev onLine (l : Two) (a : Role) : Bool := dot (label a) (normal l) == 0
abbrev base (a : Role) : List Bd := (List.finRange 117).filter (fun b => origin b == a)
abbrev ortho (l : Two) (j : Nine) : List Bd := (cert.getD l.val []).getD j.val []
abbrev rank (p : Pt) : Nat := ranks.getD p.val 0
abbrev up (p : Pt) : Pt := parents.getD p.val 0
abbrev member (p : Pt) (t : Triple) : Bool := p == t.1 || p == t.2.1 || p == t.2.2

abbrev IsNormalized (a : Vec) : Prop :=
  a.1 = 1 ∨ (a.1 = 0 ∧ (a.2.1 = 1 ∨ (a.2.1 = 0 ∧ a.2.2 = 1)))

abbrev Parallel (C : List Bd) : Prop :=
  C.length = 9 ∧ ∀ p : Pt, C.countP (fun b => member p (block b)) = 1

abbrev Adj (l : Two) (p q : Pt) : Prop :=
  p ≠ q ∧ ((List.finRange 117).any (fun b =>
    onLine l (origin b) && member p (block b) && member q (block b))) = true

set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- The labels are exactly the projective points in normalized homogeneous coordinates. -/
theorem projective_labels :
    (∀ v : Role, IsNormalized (label v)) ∧
    (∀ j k : Role, label j = label k → j = k) ∧
    (∀ a b c : Fin 3, IsNormalized (a,b,c) → ∃ v : Role, label v = (a,b,c)) ∧
    (∀ l : Two, IsNormalized (normal l)) ∧
    normal 0 ≠ normal 1 ∧
    (∀ l : Two, (List.finRange 13).countP (onLine l) = 4) ∧
    (List.finRange 13).countP (fun a => onLine 0 a && onLine 1 a) = 1 := by decide

/-- A genuine Steiner triple system: sorted triples, and every unordered pair occurs once. -/
theorem steiner :
    (∀ b : Bd, (block b).1 < (block b).2.1 ∧ (block b).2.1 < (block b).2.2) ∧
    (∀ p q : Pt, p < q →
      (List.finRange 117).countP (fun b => member p (block b) && member q (block b)) = 1) := by decide

/-- All 13 base classes are parallel, and they partition all 117 triples. -/
theorem base_resolution :
    (∀ r : Role, Parallel (base r)) ∧
    (∀ b : Bd, ((List.finRange 13).flatMap base).count b = 1) := by decide

/-- Every auxiliary class is parallel, has one block of each off-line role,
and its auxiliary resolution covers exactly the off-line blocks. -/
theorem orthogonal :
    (∀ (l : Two) (i : Nine), Parallel (ortho l i)) ∧
    (∀ (l : Two) (i : Nine) (r : Role),
      (ortho l i).countP (fun b => origin b == r) = if onLine l r then 0 else 1) ∧
    (∀ (l : Two) (b : Bd), ((List.finRange 9).flatMap (ortho l)).count b =
      if onLine l (origin b) then 0 else 1) := by decide

/-- Every cross-resolution intersection has at most one triple. -/
theorem compatible :
    ∀ i j : Nine, (ortho 0 i).countP (fun b => (ortho 1 j).contains b) ≤ 1 := by decide

theorem parent_descent : ∀ v : Pt, v ≠ 0 → rank (up v) < rank v ∧ Adj 1 (up v) v := by decide

/-- The second line's graph is connected at point zero, in the mathematical
sense of a path in its adjacency relation, not just a numerical screen. -/
theorem second_connected (v : Pt) : Relation.ReflTransGen (Adj 1) 0 v := by
  apply (measure rank).wf.induction v
  intro w ih
  by_cases h : w = 0
  · subst w
    exact .refl
  · obtain ⟨decr, e⟩ := parent_descent w h
    exact (ih (up w) decr).tail e

/-- In particular no nine-point component contains zero in that graph. -/
theorem no_closed_nine_at_zero (S : Pt → Bool) (h0 : S 0 = true)
    (closed : ∀ u v : Pt, S u = true → Adj 1 u v → S v = true) :
    (List.finRange 27).countP S ≠ 9 := by
  have all (v : Pt) : S v = true := by
    induction second_connected v with
    | refl => exact h0
    | tail _ e ih => exact closed _ _ ih e
  have hx : S = fun _ => true := funext all
  rw [hx]
  decide

/-- The single semantic endpoint for the displayed, explicitly labelled KTS(27). -/
theorem tomar_8_1_counterexample :
    (∀ v : Role, IsNormalized (label v)) ∧
    (∀ j k : Role, label j = label k → j = k) ∧
    (∀ a b c : Fin 3, IsNormalized (a,b,c) → ∃ v : Role, label v = (a,b,c)) ∧
    (∀ l : Two, IsNormalized (normal l)) ∧
    normal 0 ≠ normal 1 ∧
    (∀ l : Two, (List.finRange 13).countP (onLine l) = 4) ∧
    (List.finRange 13).countP (fun a => onLine 0 a && onLine 1 a) = 1 ∧
    (∀ b : Bd, (block b).1 < (block b).2.1 ∧ (block b).2.1 < (block b).2.2) ∧
    (∀ p q : Pt, p < q →
      (List.finRange 117).countP (fun b => member p (block b) && member q (block b)) = 1) ∧
    (∀ r : Role, Parallel (base r)) ∧
    (∀ b : Bd, ((List.finRange 13).flatMap base).count b = 1) ∧
    (∀ (l : Two) (i : Nine), Parallel (ortho l i)) ∧
    (∀ (l : Two) (i : Nine) (r : Role),
      (ortho l i).countP (fun b => origin b == r) = if onLine l r then 0 else 1) ∧
    (∀ (l : Two) (b : Bd), ((List.finRange 9).flatMap (ortho l)).count b =
      if onLine l (origin b) then 0 else 1) ∧
    (∀ i j : Nine, (ortho 0 i).countP (fun b => (ortho 1 j).contains b) ≤ 1) ∧
    (∀ S : Pt → Bool, S 0 = true →
       (∀ u v : Pt, S u = true → Adj 1 u v → S v = true) →
       (List.finRange 27).countP S ≠ 9) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := projective_labels
  exact ⟨a,b,c,d,e,f,g,steiner.1,steiner.2,base_resolution.1,base_resolution.2,
    orthogonal.1,orthogonal.2.1,orthogonal.2.2,compatible,no_closed_nine_at_zero⟩

#print axioms tomar_8_1_counterexample

#print axioms projective_labels
#print axioms steiner
#print axioms base_resolution
#print axioms orthogonal
#print axioms compatible
#print axioms no_closed_nine_at_zero

end TwoLine
