import URMExterior

namespace URMForestLift.Reduction

variable {I V W : Type} [LinearOrder V] [LinearOrder W]

/-- Unordered incidence, keeping the occurrence name separate. -/
def Same (u v : V × V) := u = v ∨ u = v.swap

def face (x : V) (z : V × V) := if z.1 = x then z.swap else z

def project {x y : V} (d : x ≠ y) (z : V) : {v // v ≠ x} :=
  ⟨squash x y z, by unfold squash; split <;> grind⟩

def old {x y : V} (d : x ≠ y) (z : V × V) :=
  (face x z).map (project d) (project d)

def decode (x : V) (z : Option {v : V // v ≠ x} × Option {v : V // v ≠ x}) :=
  z.map (Equiv.optionSubtypeNe x) (Equiv.optionSubtypeNe x)

variable {x y : V}

theorem old_same (d : x ≠ y) (z : V × V) :
    Same ((old d z).map Subtype.val Subtype.val) (z.map (squash x y) (squash x y)) := by
  unfold old face
  split
  · exact .inr rfl
  · exact .inl rfl

theorem untouched (d : x ≠ y) (z : V × V) (h : ¬ (z.1 = x ∨ z.2 = x)) :
    Same (decode x (some (old d z).1, some (old d z).2)) z := by
  obtain ⟨a,b⟩ := not_or.mp h
  left
  simp [decode,old,face,project,squash,a,b]

theorem cut (d : x ≠ y) (z : V × V) (ne : z.1 ≠ z.2)
    (h : z.1 = x ∨ z.2 = x) :
    Same (decode x (some (old d z).1, none)) z ∧ (old d z).2.val = y := by
  rcases z with ⟨u,v⟩
  change u ≠ v at ne
  change u = x ∨ v = x at h
  rcases h with rfl | rfl
  · simp [Same,decode,old,face,project,squash,Ne.symm ne]
  · simp [Same,decode,old,face,project,squash,ne]

end URMForestLift.Reduction

namespace URMForestLift.Reduction

variable {I V W : Type} [LinearOrder V] [LinearOrder W]
    {x y : V} {a : I → Prop} {i : I}

abbrev Rem (a : I → Prop) (i : I) := {j // a j ∧ j ≠ i}

/-- The actual Option lift, including its action on every retained set.
The old endpoint map is oriented before the lift. -/
theorem identify (p : I → V × V) (w : I → W) (d : x ≠ y) (hi : a i)
    (ends : p i = (x,y) ∨ p i = (y,x))
    (simple : ∀ j, a j → (p j).1 ≠ (p j).2)
    (best : ∀ j, a j → ((p j).1 = x ∨ (p j).2 = x) → w j ≤ w i)
    (unique : ∀ j, a j → j ≠ i → ((p j).1 = x ∨ (p j).2 = x) →
      ∀ k, a k → k ≠ i → ((p k).1 = x ∨ (p k).2 = x) → k = j) :
    let u := fun j : Rem a i => old d (p j.val)
    let v := fun j : Rem a i => w j.val
    ∃ q : Option (Rem a i) → Option {z : V // z ≠ x} × Option {z : V // z ≠ x},
      ∃ L : Lift u v q (score v (w i)),
        L.vertex = some ∧ L.up = extend ∧ L.down = (fun r j => r (some j)) ∧
        ∀ e, Same (decode x (q e)) (p (slot hi e).val) := by
  classical
  intro u v
  have strong : Same (x,y) (p i) := by
    rcases ends with h|h <;> simp [Same,h]
  by_cases h : ∃ j : Rem a i, (p j.val).1 = x ∨ (p j.val).2 = x
  · obtain ⟨j,hj⟩ := h
    have c := cut d _ (simple _ j.property.1) hj
    refine ⟨_, subdivision u v j (w i) (best _ j.property.1 hj), rfl,rfl,rfl,?_⟩
    rintro (_|k)
    · change Same (decode x (none,some (old d (p j.val)).2)) (p i)
      simpa [decode,c.2] using strong
    · by_cases eq : k = j
      · subst k
        simpa [splitEdge,slot,u] using c.1
      · have off : ¬ ((p k.val).1 = x ∨ (p k.val).2 = x) :=
          fun hk => eq (Subtype.ext (unique _ j.property.1 j.property.2 hj _ k.property.1 k.property.2 hk))
        simpa [splitEdge,slot,u,eq] using untouched d _ off
  · refine ⟨_, pendant u v ⟨y,Ne.symm d⟩ (w i),rfl,rfl,rfl,?_⟩
    rintro (_|k)
    · simpa [leaf,decode,slot] using strong
    · exact untouched d _ (fun hk => h ⟨k,hk⟩)

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.old_same
#print axioms URMForestLift.Reduction.untouched
#print axioms URMForestLift.Reduction.cut
#print axioms URMForestLift.Reduction.identify
