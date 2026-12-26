import URMForestLift

namespace URMForestLift

variable {E V F U D A W : Type*} [LinearOrder W]

/-- A fixed expansion recipe provides both a deterministic lifting map
and an inverse on the resulting forests. -/
structure Lift (p : E → V × V) (w : E → W) (q : F → U × U) (v : F → W) where
  vertex : V → U
  up : (E → Prop) → F → Prop
  down : (F → Prop) → E → Prop
  recover : ∀ s, down (up s) = s
  greedy : ∀ s, Greedy p w s → Greedy q v (up s)
  loss : ∀ s (sel : W → Prop), (∃ e, ¬ up s e ∧ sel (v e)) ↔ (∃ e, ¬ s e ∧ sel (w e))
  reach : ∀ s t x y,
    Path q (fun e => up s e ∧ t ≤ v e) (vertex x) (vertex y) ↔
    Path p (fun e => s e ∧ t ≤ w e) x y

variable {p : E → V × V} {w : E → W} {q : F → U × U} {v : F → W}

/-- Compose arbitrarily many recorded reductions in reverse order. -/
def Lift.thenLift {r : D → A × A} {z : D → W}
    (a : Lift p w q v) (b : Lift q v r z) : Lift p w r z where
  vertex := b.vertex ∘ a.vertex
  up := b.up ∘ a.up
  down := a.down ∘ b.down
  recover s := by simp only [Function.comp_apply, b.recover, a.recover]
  greedy s h := b.greedy _ (a.greedy s h)
  loss s sel := (b.loss _ sel).trans (a.loss s sel)
  reach s t x y := (b.reach _ t _ _).trans (a.reach s t x y)

def subdivision [DecidableEq E] (p : E → V × V) (w : E → W) (i : E)
    (b : W) (hb : w i ≤ b) : Lift p w (splitEdge p i) (score w b) where
  vertex := some
  up := extend
  down r e := r (some e)
  recover _ := rfl
  greedy _ h := splitGreedy p i h hb
  loss s := lost_iff s w b
  reach s := recompress p i s w hb

def leaf (p : E → V × V) (u : V) : Option E → Option V × Option V
  | none => (none,some u)
  | some e => (some (p e).1,some (p e).2)

theorem prune (p : E → V × V) (u : V) {s : E → Prop} {r : Option E → Prop}
    (hs : ∀ e, r (some e) → s e) {x y}
    (h : Path (leaf p u) r (some x) (some y)) : Path p s x y := by
  apply transport (fun z => z.getD u) _ h
  rintro (_|e) he
  · exact .refl
  · exact direct e (hs e he)

def pendant (p : E → V × V) (w : E → W) (u : V) (b : W) :
    Lift p w (leaf p u) (score w b) where
  vertex := some
  up := extend
  down r e := r (some e)
  recover _ := rfl
  loss s := lost_iff s w b
  reach s t x y := by
    constructor
    · exact prune p u (fun _ h => h)
    · intro path
      apply transport some _ path
      exact fun e h => direct (p := leaf p u) (s := fun f => extend s f ∧ t ≤ score w b f) (some e) h
  greedy s g := by
    constructor
    · rintro (_|j) hj h
      · rcases h.cases_head with eq | ⟨z,⟨_|e,he,ends⟩,_⟩
        · cases eq
        · exact he.2 rfl
        · simp [leaf] at ends
      · exact g.bridge j hj (prune p u
          (fun e he => ⟨he.1,fun eq => he.2 (congrArg some eq)⟩) h)
    · rintro (_|j)
      · exact direct none ⟨trivial,le_rfl⟩
      · exact transport some (fun e h => direct (some e) h) (g.span j)

end URMForestLift
#print axioms URMForestLift.pendant
#print axioms URMForestLift.subdivision
#print axioms URMForestLift.Lift.thenLift

namespace URMForestLift
variable {E F V W : Type*} [LinearOrder W]

/-- Substitute threshold paths for the edges of a child. The parent
may contain additional occurrences from another child or a new edge. -/
theorem substitute {p : E → V × V} {w : E → W} {s : E → Prop}
    (g : Greedy p w s) {q : F → V × V} {v : F → W} {r : F → Prop}
    (h : ∀ e, s e → Path q (fun f => r f ∧ w e ≤ v f) (p e).1 (p e).2)
    (i : E) : Path q (fun f => r f ∧ w i ≤ v f) (p i).1 (p i).2 := by
  apply transport id _ (g.span i)
  intro j hj
  apply transport id _ (h j hj.1)
  exact fun f hf => direct f ⟨hf.1,hj.2.trans hf.2⟩

/-- On the common vertex universe after gluing, the parent bridge test
and spanning tests for just the retained child occurrences suffice for
the full union. The sum tags keep parallel occurrences distinct. -/
theorem joinGreedy {p : E → V × V} {w : E → W} {s : E → Prop}
    {q : F → V × V} {v : F → W} {r : F → Prop}
    (a : Greedy p w s) (b : Greedy q v r) (k : E ⊕ F → Prop)
    (bridge : ∀ i, k i → ¬ Path (Sum.elim p q) (fun e => k e ∧ e ≠ i)
      (Sum.elim p q i).1 (Sum.elim p q i).2)
    (span : ∀ i, Sum.elim s r i →
      Path (Sum.elim p q) (fun e => k e ∧ Sum.elim w v i ≤ Sum.elim w v e)
        (Sum.elim p q i).1 (Sum.elim p q i).2) :
    Greedy (Sum.elim p q) (Sum.elim w v) k := by
  refine ⟨bridge,?_⟩
  rintro (i|j)
  · exact substitute a (q := Sum.elim p q) (v := Sum.elim w v) (r := k)
      (fun e => span (.inl e)) i
  · exact substitute b (q := Sum.elim p q) (v := Sum.elim w v) (r := k)
      (fun e => span (.inr e)) j

end URMForestLift
#print axioms URMForestLift.substitute
#print axioms URMForestLift.joinGreedy
