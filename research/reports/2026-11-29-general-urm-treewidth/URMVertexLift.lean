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
