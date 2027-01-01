import URMSlotRead

namespace URMForestLift.Reduction.Summary.Bits.Program
open Finset URMChoice
variable {b n m : ℕ} {R : Type} [CommRing R]

def coverage (u : State b) := u.2.2.2.1

theorem key_cover (s : Row b n m) : coverage (key s) = s.2.1 :=
  (canonical_flags s).2

/-- The coefficient is a single signed monomial before aggregation. -/
structure Contribution (p : State b × Value R) (d : Fin b → Bool) (w : ℤ) (z : R) : Prop where
  bits : coverage p.1 = d
  score : p.2.1 = w
  factor : ∃ h : ℕ, p.2.2 = (-1 : R)^h * z

theorem finish_spec {e : Output.Entry b} {a d : Fin b → Bool}
    (h : Emitted e a d) (w : ℤ) (z : R) : Contribution (finish w z e) d w z := by
  obtain ⟨k,hk⟩ := h.sign
  refine ⟨(key_cover _).trans h.covered,rfl,k,?_⟩
  change (e.2.2.2 : R) * z = _
  rw [hk]
  simp

theorem intro_contribution (x : Fin b) (u : State b) {p : State b × Value R}
    (hp : p ∈ introduce x u) : Contribution p (coverage u) 0 1 := by
  simp only [introduce] at hp
  split at hp
  · simp at hp
  · rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨rfl,rfl,0,by simp⟩
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨key_cover _,rfl,0,by simp⟩

theorem of_toList {A : Type} {o : Option A} {e : A} (h : e ∈ o.toList) : o = some e := by
  cases o <;> simp_all

theorem drop_contribution (x : Fin b) (u : State b) {p : State b × Value R}
    (hp : p ∈ forget x u) : Contribution p (Forget.clear x (coverage u)) 0 1 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have eq : Forget.branch u.2.2 x = some e := of_toList he
  exact finish_spec (Forget.read _ _ eq).2 _ _

theorem edge_contribution (X : R) (x y : Fin b) (r a : Bool) (w : ℤ) (u : State b)
    {p : State b × Value R} (hp : p ∈ edge X x y r a w u) :
    (r = false ∧ Contribution p (coverage u) 0 1) ∨
    (a = true ∧ coverage u x = false ∧ coverage u y = false ∧
      Contribution p (Edge.covered u.2.2 x y true) w (-X)) := by
  simp only [edge] at hp
  rcases List.mem_append.mp hp with l|q
  · left
    cases r with
    | true => simp at l
    | false =>
      simp only [Bool.false_eq_true,if_false] at l
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp l
      have eq : Edge.branch u.2.2 x y false = some e := of_toList he
      have same : Edge.covered u.2.2 x y false = coverage u := by
        funext i
        simp [Edge.covered,coverage]
      rw [← same]
      exact ⟨rfl,finish_spec (Edge.read _ _ _ _ eq).2 _ _⟩
  · right
    cases a with
    | false => simp at q
    | true =>
      simp only [if_true] at q
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp q
      have eq : Edge.branch u.2.2 x y true = some e := of_toList he
      have h := Edge.read _ _ _ _ eq
      obtain ⟨_,hx,hy,_⟩ := h.1 rfl
      exact ⟨rfl,hx,hy,finish_spec h.2 _ _⟩

theorem join_contribution (u v : State b) {p : State b × Value R} (hp : p ∈ join u v) :
    (∀ i, coverage u i = true → coverage v i = false) ∧
    Contribution p (fun i => coverage u i || coverage v i) 0 1 := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  obtain ⟨c,_,hc⟩ := List.mem_filterMap.mp he
  have h := RowJoin.read _ _ c hc
  exact ⟨fun i => (h.1 i).2.2,finish_spec h.2 _ _⟩

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMForestLift.Reduction.Summary.Bits.Program.key_cover
#print axioms URMForestLift.Reduction.Summary.Bits.Program.finish_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.intro_contribution
#print axioms URMForestLift.Reduction.Summary.Bits.Program.of_toList
#print axioms URMForestLift.Reduction.Summary.Bits.Program.drop_contribution
#print axioms URMForestLift.Reduction.Summary.Bits.Program.edge_contribution
#print axioms URMForestLift.Reduction.Summary.Bits.Program.join_contribution
