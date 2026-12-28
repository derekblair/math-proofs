import MathProofs.HasseJump.AnnotationReach

/-! # Local tests at two named vertices

The two remaining layers suffice for a possible intermediate vertex
and a separating cut. A repeated singleton denotes the same vertex.
-/

namespace HasseJump.Clique.Verifier
open HasseTreedepth

variable {V K : Type} {g : Graph V K} {p q : K → Prop} {x y : V}

def coverAt (s : Layer (Layer Base) K) (p q : K → Prop) : Prop :=
  precedes (oneCut s) p q ∧ allPoints s fun t =>
    precedes t (p ∘ Prod.fst) Prod.snd → ¬ precedes t Prod.snd (q ∘ Prod.fst)

def degrees (s : Layer (Layer Base) K) (p q : K → Prop) : Prop :=
  allPoints s fun t =>
    (t.1.2.2 true (p ∘ Prod.fst) (q ∘ Prod.fst) →
      t.1.2.2 true (p ∘ Prod.fst) Prod.snd → same t.1 (q ∘ Prod.fst) Prod.snd) ∧
    (t.1.2.2 true (q ∘ Prod.fst) (p ∘ Prod.fst) →
      t.1.2.2 true Prod.snd (p ∘ Prod.fst) → same t.1 (q ∘ Prod.fst) Prod.snd)

theorem Names.keep (hx : Names g p x) (z : V) : Names (point g z) (p ∘ Prod.fst) x :=
  fun v => hx v

theorem newest (g : Graph V K) (z : V) : Names (point g z) Prod.snd z := fun _ => Iff.rfl

private theorem arrow_iff {a b c d : Prop} (h : a ↔ b) (k : c ↔ d) :
    (a → c) ↔ (b → d) :=
  ⟨fun f x => k.mp (f (h.mpr x)),fun f x => k.mpr (f (h.mp x))⟩

theorem coverAt_iff (hx : Names g p x) (hy : Names g q y) :
    coverAt (tests.layer.layer.view g) p q ↔ Covers (StrictPath (g.edge false)) x y := by
  rw [coverAt,oneCut_view,allPoints_iff tests,Covers]
  refine and_congr (precedes_iff hx hy) (forall_congr' fun z => ?_)
  exact arrow_iff (precedes_iff (hx.keep z) (newest g z))
    (not_congr (precedes_iff (newest g z) (hy.keep z)))

theorem degrees_iff (hx : Names g p x) (hy : Names g q y) :
    degrees (tests.layer.layer.view g) p q ↔ ∀ z,
      (g.edge true x y → g.edge true x z → y = z) ∧
      (g.edge true y x → g.edge true z x → y = z) := by
  rw [degrees,allPoints_iff tests]
  refine forall_congr' fun z => ?_
  have a := hx.keep z
  have b := hy.keep z
  have c := newest g z
  exact and_congr
    (arrow_iff (edge_iff true a b) (arrow_iff (edge_iff true a c) (same_iff b c)))
    (arrow_iff (edge_iff true b a) (arrow_iff (edge_iff true c a) (same_iff b c)))

/-- Test a cycle on any input arc, but strict growth only on unused covers. -/
def checkPair (s : Layer (Layer Base) K) (p q : K → Prop) : Prop :=
  (s.1.2.2 false p q → ¬ reaches (oneCut s) false q p) ∧
  (s.1.2.2 true p q → coverAt s p q) ∧ degrees s p q ∧
  (coverAt s p q → ¬ s.1.2.2 true p q → ¬ reaches (oneCut s) true q p)

def PairRule (g : Graph V K) (x y : V) : Prop :=
  (g.edge false x y → ¬ CutPath (g.edge false) y x) ∧
  (g.edge true x y → Covers (StrictPath (g.edge false)) x y) ∧
  (∀ z, (g.edge true x y → g.edge true x z → y = z) ∧
    (g.edge true y x → g.edge true z x → y = z)) ∧
  (Covers (StrictPath (g.edge false)) x y → ¬ g.edge true x y →
    ¬ CutPath (fun v w => g.edge false v w ∨ g.edge true w v) y x)

theorem checkPair_iff (hx : Names g p x) (hy : Names g q y) :
    checkPair (tests.layer.layer.view g) p q ↔ PairRule g x y := by
  rw [checkPair,oneCut_view]
  exact and_congr (arrow_iff (edge_iff false hx hy) (not_congr (reaches_iff hy hx)))
    (and_congr (arrow_iff (edge_iff true hx hy) (coverAt_iff hx hy))
      (and_congr (degrees_iff hx hy) (arrow_iff (coverAt_iff hx hy)
        (arrow_iff (not_congr (edge_iff true hx hy)) (not_congr (reverse_iff hy hx))))))

end HasseJump.Clique.Verifier
