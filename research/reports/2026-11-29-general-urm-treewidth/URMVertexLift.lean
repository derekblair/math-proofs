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

namespace URMForestLift.Reduction
variable {E F V U : Type} {p : E → V × V} {q : F → U × U}
    {f : E → F} {g : V → U}

/-- Endpoint reversal has no effect on the path test. -/
theorem mappedEdge (ends : ∀ i, Same ((p i).map g g) (q (f i)))
    {r : F → Prop} (i : E) (h : r (f i)) :
    Path q r (g (p i).1) (g (p i).2) := by
  change Path q r ((p i).map g g).1 ((p i).map g g).2
  rcases ends i with e|e <;> rw [e]
  · exact direct _ h
  · exact reversePath (direct _ h)

theorem mappedTest (ends : ∀ i, Same ((p i).map g g) (q (f i)))
    (inj : Function.Injective g) {s : E → Prop} {r : F → Prop}
    (image : ∀ j, r j ↔ ∃ i, s i ∧ f i = j) (k : E) :
    Path p s (p k).1 (p k).2 ↔ Path q r (q (f k)).1 (q (f k)).2 := by
  have inv : ∃ b : U → V, Function.LeftInverse b g :=
    haveI : Nonempty V := ⟨(p k).1⟩
    ⟨_, Function.leftInverse_invFun inj⟩
  obtain ⟨b,hb⟩ := inv
  have back : ∀ i, Path q r (g (p i).1) (g (p i).2) ↔ Path q r (q (f i)).1 (q (f i)).2 := by
    intro i
    change Path q r ((p i).map g g).1 ((p i).map g g).2 ↔ _
    rcases ends i with e|e <;> rw [e]
    · exact ⟨reversePath,reversePath⟩
  rw [← back]
  constructor
  · exact transport g (fun i h => mappedEdge ends i ((image _).mpr ⟨i,h,rfl⟩))
  · intro h
    have step : ∀ j, r j → Path p s (b (q j).1) (b (q j).2) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := (image j).mp hj
      have a := direct (p := p) i hi
      rcases ends i with e|e
      · rw [← e]
        simpa [hb _] using a
      · rw [show q (f i) = ((p i).map g g).swap by rw [e]; rfl]
        simpa [hb _] using reversePath a
    simpa only [hb _] using transport b step h

/-- Naturality of the actual scan, including ties, when the list order
is transported and the target may have unused names. -/
theorem mappedScan (ends : ∀ i, Same ((p i).map g g) (q (f i)))
    (inj : Function.Injective g) (l : List E) {s : E → Prop} {r : F → Prop}
    (image : ∀ j, r j ↔ ∃ i, s i ∧ f i = j) :
    ∀ j, scan q r (l.map f) j ↔ ∃ i, scan p s l i ∧ f i = j := by
  classical
  induction l generalizing s r with
  | nil => exact image
  | cons k l ih =>
    rw [List.map_cons,scan]
    simp only [scan,mappedTest ends inj image k]
    apply ih
    intro j
    split
    · exact image j
    · simp only [image]
      grind

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.mappedEdge
#print axioms URMForestLift.Reduction.mappedTest
#print axioms URMForestLift.Reduction.mappedScan

namespace URMForestLift.Reduction
variable {E F V U W Z : Type} [LinearOrder W] [LinearOrder Z]
    {p : E → V × V} {q : F → U × U} {w : E → W} {v : F → Z}
    {s : E → Prop} {r : F → Prop} {f : E → F} {g : V → U}

/-- A lost score class stays lost after adding edges or identifying
vertices. The two greedy certificates need not share a tie order. -/
theorem lostClass (a : Greedy p w s) (b : Greedy q v r)
    (ends : ∀ i, Same ((p i).map g g) (q (f i))) (inj : Function.Injective f)
    {m : W → Z} (mono : StrictMono m) (scores : ∀ i, v (f i) = m (w i))
    (i : E) (lost : ¬ s i) : ∃ j, ¬ r j ∧ v j = m (w i) := by
  by_contra! allKept
  have keep : ∀ j, v j = m (w i) → r j := fun j eq => by
    by_contra h
    exact allKept j h eq
  apply b.bridge (f i) (keep _ (scores i))
  let t := fun j => r j ∧ j ≠ f i
  have path : Path q t (g (p i).1) (g (p i).2) := by
    apply transport g _ (a.span i)
    intro j hj
    have edge : Path q t (q (f j)).1 (q (f j)).2 := by
      rcases hj.2.eq_or_lt with eq|lt
      · exact direct _ ⟨keep _ (by rw [scores,eq]), fun e => lost (by rw [← inj e]; exact hj.1)⟩
      · apply transport id _ (b.span (f j))
        intro k hk
        refine direct k ⟨hk.1,?_⟩
        intro eq
        have h := hk.2
        rw [eq,scores,scores] at h
        exact (mono lt).not_ge h
    change Path q t ((p j).map g g).1 ((p j).map g g).2
    rcases ends j with e|e <;> rw [e]
    · exact edge
    · exact reversePath edge
  change Path q t ((p i).map g g).1 ((p i).map g g).2 at path
  rcases ends i with e|e <;> rw [e] at path
  · exact path
  · exact reversePath path

theorem tieLoss (a : Greedy p w s) {u : E → Prop} (b : Greedy p w u) (sel : W → Prop) :
    (∃ i, ¬ s i ∧ sel (w i)) ↔ ∃ i, ¬ u i ∧ sel (w i) := by
  have step : ∀ {s u : E → Prop}, Greedy p w s → Greedy p w u →
      (∃ i, ¬ s i ∧ sel (w i)) → ∃ i, ¬ u i ∧ sel (w i) := by
    rintro s u c d ⟨i,hi,h⟩
    obtain ⟨j,hj,eq⟩ := lostClass c d (g := id) (f := id) (fun _ => .inl rfl)
      Function.injective_id strictMono_id (fun _ => rfl) i hi
    change w j = w i at eq
    exact ⟨j,hj,by rw [eq]; exact h⟩
  exact ⟨step a b,step b a⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.lostClass
#print axioms URMForestLift.Reduction.tieLoss

namespace URMForestLift.Reduction
variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}
    {q : F → V × V} {v : F → W} {s u : E ⊕ F → Prop}

/-- Compare independent greedy runs on either side of an entire trace. -/
theorem Trace.tieLoss (tr : Trace w b g l r) (out : Exterior g b q)
    (full : On (Sum.elim g.ends q) (Sum.elim w v) (active g) u)
    (small : On (Sum.elim r.ends q) (Sum.elim w v) (active r) s) (sel : W → Prop) :
    (∃ j, active g j ∧ ¬ u j ∧ sel (Sum.elim w v j)) ↔
    (∃ j, active r j ∧ ¬ s j ∧ sel (Sum.elim w v j)) := by
  have lifted := tr.liftOn out small
  have eq := Reduction.tieLoss ((on_iff full.sub).mp full) ((on_iff lifted.sub).mp lifted) sel
  rw [← tr.loss (s := s) (v := v) sel]
  constructor
  · rintro ⟨i,hi,h,c⟩
    obtain ⟨j,hj,k⟩ := eq.mp ⟨⟨i,hi⟩,h,c⟩
    exact ⟨j.val,j.property,hj,k⟩
  · rintro ⟨i,hi,h,c⟩
    obtain ⟨j,hj,k⟩ := eq.mpr ⟨⟨i,hi⟩,h,c⟩
    exact ⟨j.val,j.property,hj,k⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.tieLoss
