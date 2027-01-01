import URMIntroduce

namespace URMForestLift.Reduction
open Finset Summary.Bits

variable {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]

/-- Every endpoint after compression was already an endpoint before it.
In particular an isolated, reserved bag slot cannot acquire an edge. -/
theorem Trace.endpoints {w : E → W} {b : Finset V} {g r : Tree E V} {l}
    (tr : Trace w b g l r) (P : V → Prop) :
    (∀ i ∈ g.edges, P (g.ends i).1 ∧ P (g.ends i).2) →
    ∀ i ∈ r.edges, P (r.ends i).1 ∧ P (r.ends i).2 := by
  induction tr with
  | stop => exact id
  | alone _ _ _ _ ih => exact ih
  | @step t x y i _ _ _ _ _ _ hi pair _ ih =>
    intro ok
    apply ih
    have py : P y := by
      have h := ok i hi
      rcases pair with e|e <;> rw [e] at h
      · exact h.2
      · exact h.1
    have keep (z) (hz : P z) : P (squash x y z) := by
      unfold squash
      split <;> assumption
    intro j hj
    obtain ⟨u,v⟩ := ok j (mem_erase.mp hj).2
    exact ⟨keep _ u,keep _ v⟩

namespace Output

def Proper {k : ℕ} (z : Entry k) : Prop :=
  Clean z.2.2.1 ∧ z.1 ≤ 3*k ∧ z.2.1 ≤ 3*k

def resize {k b : ℕ} (h : k = b) (z : Entry k) : Entry b := h ▸ z

theorem proper_resize {k b : ℕ} (h : k = b) (z : Entry k) (hz : Proper z) :
    Proper (resize h z) := by
  subst b
  exact hz

variable (B b : Finset V) (t : Tree E V) (d : V → Bool) (u : V → W)
    (w : E → W ×ₗ Bool)

theorem row_clean (cover : ∀ x ∈ B, x ∉ b → d x = false)
    (ends : ∀ i ∈ t.edges, ((t.ends i).1 ∈ B → (t.ends i).1 ∈ b) ∧
      ((t.ends i).2 ∈ B → (t.ends i).2 ∈ b)) :
    Clean (row B b t d u w) := by
  refine ⟨row_forest B t,?_⟩
  intro i hi
  have hb := B.orderEmbOfFin_mem rfl i
  have out : B.orderEmbOfFin rfl i ∉ b := by
    change mask B b i = false at hi
    simpa [mask] using hi
  refine ⟨cover _ hb out,fun j => ?_⟩
  have h := ends _ (t.edges.orderEmbOfFin_mem rfl j)
  rw [← endpoints_spec B t j] at h
  change (endpoints B t j).1 ≠ .inl i ∧ (endpoints B t j).2 ≠ .inl i
  simp only [Prod.map] at h
  constructor
  · intro e
    rw [e] at h
    exact out (h.1 hb)
  · intro e
    rw [e] at h
    exact out (h.2 hb)

variable [Fintype E] [Fintype V] (p : E → V × V) (old : Finset V)

/-- A common scan for numbered branches. All occurrence names are live,
even when some vertices are isolated placeholders. -/
def runAll :=
  emit B b p w old univ univ d u (subset_univ _)
    (by intro i _; exact ⟨mem_univ _,mem_univ _⟩)

theorem runAll_iff :
    (runAll B b d u w p old).isSome = true ↔
    ∀ i, (ofLex (w i)).2 = false →
      i ∈ accepted p w (fun e => e ∈ (univ : Finset E)) := by
  unfold runAll
  rw [emit_iff]
  exact ⟨fun h i => h i (mem_univ _),fun h i _ => h i⟩

theorem runAll_proper (hb : b ⊆ B) (cover : ∀ x ∈ B, x ∉ b → d x = false)
    (ends : ∀ i, ((p i).1 ∈ B → (p i).1 ∈ b) ∧ ((p i).2 ∈ B → (p i).2 ∈ b))
    {z : Entry B.card} (hz : runAll B b d u w p old = some z) : Proper z := by
  unfold runAll emit at hz
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp hz
  have bounds := entry_bound B b old univ d u w c
  have le := Nat.mul_le_mul_left 3 (card_le_card hb)
  refine ⟨row_clean B b c.tree d u w cover ?_,bounds.1.trans le,bounds.2.trans le⟩
  exact c.trace.endpoints (fun x => x ∈ B → x ∈ b) (fun i _ => ends i)

end Output
end URMForestLift.Reduction

#print axioms URMForestLift.Reduction.Trace.endpoints
#print axioms URMForestLift.Reduction.Output.proper_resize
#print axioms URMForestLift.Reduction.Output.row_clean
#print axioms URMForestLift.Reduction.Output.runAll_iff
#print axioms URMForestLift.Reduction.Output.runAll_proper
