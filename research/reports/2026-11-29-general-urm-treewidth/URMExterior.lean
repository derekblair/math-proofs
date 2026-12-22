import URMReduction
import URMKruskal

namespace URMForestLift.Reduction
variable {I V W : Type} [LinearOrder V] [LinearOrder W]

/-- Greedy on a fixed universe with inactive occurrence names. -/
structure On (p : I → V × V) (w : I → W) (a s : I → Prop) : Prop where
  sub : ∀ i, s i → a i
  forest : Acyclic p s
  span : ∀ i, a i → Path p (fun e => s e ∧ w i ≤ w e) (p i).1 (p i).2

def shrink (p : I → V × V) (x y : V) (j : I) :=
  (squash x y (p j).1, squash x y (p j).2)

variable {p : I → V × V} {w : I → W} {a s : I → Prop} {x y : V} {i : I}

omit [LinearOrder V] in
theorem stuck (h : ∀ e, s e → (p e).1 ≠ x ∧ (p e).2 ≠ x)
    (path : Path p s x y) : x = y := by
  rcases path.cases_head with eq|⟨_,⟨e,he,ends⟩,_⟩
  · exact eq
  · have := h e he
    grind

/-- Restoring the strong half cannot close a cycle. The only other
incidence would then fail its bridge test after contraction. -/
theorem strongBridge (d : x ≠ y)
    (unique : ∀ j, s j → ((p j).1 = x ∨ (p j).2 = x) →
      ∀ k, s k → ((p k).1 = x ∨ (p k).2 = x) → k = j)
    (f : Acyclic (shrink p x y) s) : ¬ Path p s x y := by
  intro path
  obtain ⟨j,hj,inc⟩ : ∃ j, s j ∧ ((p j).1 = x ∨ (p j).2 = x) := by
    rcases path.cases_head with eq|⟨_,⟨j,hj,ends⟩,_⟩
    · exact (d eq).elim
    · exact ⟨j,hj,by grind⟩
  let r := fun e => s e ∧ e ≠ j
  have fix : ∀ z, Path p r x z → x = z := fun _ =>
    stuck (fun k hk => not_or.mp (fun h => hk.2 (unique j hj inc k hk.1 h)))
  have project : ∀ z, Path p r z y →
      Path (shrink p x y) r (squash x y z) (squash x y y) :=
    fun _ => transport (squash x y) (fun e he => direct (p := shrink p x y) e he)
  apply f j hj
  rcases oneMore p (s := r) j (fun e he => by unfold r; tauto) path with h|⟨h,k⟩|⟨h,k⟩
  · exact (d (fix _ h)).elim
  · simpa only [shrink, ← fix _ h, squash, if_pos, if_neg d.symm] using reversePath (project _ k)
  · simpa only [shrink, ← fix _ h, squash, if_pos, if_neg d.symm] using project _ k

theorem restore (d : x ≠ y) (hi : a i)
    (ends : p i = (x,y) ∨ p i = (y,x))
    (best : ∀ j, a j → ((p j).1 = x ∨ (p j).2 = x) → w j ≤ w i)
    (unique : ∀ j, a j → j ≠ i → ((p j).1 = x ∨ (p j).2 = x) →
      ∀ k, a k → k ≠ i → ((p k).1 = x ∨ (p k).2 = x) → k = j)
    (g : On (shrink p x y) w (fun e => a e ∧ e ≠ i) s) :
    On p w a (fun e => s e ∨ e = i) := by
  have xy : ∀ r : I → Prop, r i → Path p r x y := by
    intro r hr
    have h := direct (p := p) i hr
    rcases ends with e|e <;> rw [e] at h
    · exact h
    · exact reversePath h
  constructor
  · rintro j (h|rfl)
    · exact (g.sub j h).1
    · exact hi
  · have h := strongBridge d (fun j hj inc k hk => unique j (g.sub j hj).1 (g.sub j hj).2
        inc k (g.sub k hk).1 (g.sub k hk).2) g.forest
    apply addBridge
    · intro j hj path
      exact g.forest j hj (transport (squash x y)
        (fun e he => direct (p := shrink p x y) e he) path)
    · rcases ends with e|e <;> rw [e]
      · exact h
      · exact fun a => h (reversePath a)
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact direct i ⟨.inr rfl,le_rfl⟩
    let r := fun e => (s e ∨ e = i) ∧ w j ≤ w e
    have link : ∀ e, a e → w j ≤ w e → ∀ z, z = (p e).1 ∨ z = (p e).2 →
        Path p r z (squash x y z) := by
      intro e he le z hz
      unfold squash
      split
      · subst z
        exact xy r ⟨.inr rfl,le.trans (best e he (by grind))⟩
      · exact .refl
    refine (link j hj le_rfl _ (.inl rfl)).trans
      (Relation.ReflTransGen.trans ?_ (reversePath (link j hj le_rfl _ (.inr rfl))))
    apply transport id _ (g.span j ⟨hj,eq⟩)
    intro e he
    have l := link e (g.sub e he.1).1 he.2
    exact (reversePath (l _ (.inl rfl))).trans
      ((direct e ⟨.inl he.1,he.2⟩).trans (l _ (.inr rfl)))

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.stuck
#print axioms URMForestLift.Reduction.strongBridge
#print axioms URMForestLift.Reduction.restore
