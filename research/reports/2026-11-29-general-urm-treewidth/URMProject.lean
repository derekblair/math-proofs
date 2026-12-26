import URMParent
import URMFiniteKey

namespace URMForestLift.Reduction
variable {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
  {p : E → V × V} {w : E → W} {a s : E → Prop}

def On.toTree (run : On p w a s) (X : Finset V)
    (H : Finset E) (enum : ∀ i, i ∈ H ↔ s i)
    (inside : ∀ i, a i → (p i).1 ∈ X ∧ (p i).2 ∈ X) : Tree E V := by
  exact ⟨X,H,p,fun i hi => inside i (run.sub i ((enum i).mp hi)),by
    intro i hi path
    apply run.forest i ((enum i).mp hi)
    exact transport id (fun j hj => direct j ⟨(enum j).mp hj.1,hj.2⟩) path⟩

/-- Turn the accepted occurrences of the parent scan into the input tree
of a fresh trace, including the isolated vertices of X. -/
theorem On.recompress (run : On p w a s) (X b : Finset V) (hb : b ⊆ X)
    (H : Finset E) (enum : ∀ i, i ∈ H ↔ s i)
    (inside : ∀ i, a i → (p i).1 ∈ X ∧ (p i).2 ∈ X) :
    ∃ g : Tree E V, ∃ l r, g.vertices = X ∧ g.ends = p ∧ g.edges = H ∧
      Trace w b g l r ∧ b ⊆ r.vertices ∧
      r.vertices.card ≤ 3 * b.card ∧ r.edges.card ≤ 3 * b.card ∧
      (∀ i ∈ r.edges, s i) := by
  let g := run.toTree X H enum inside
  obtain ⟨l,r,tr,bag,_,nv,ne⟩ := reduce w b g hb
  exact ⟨g,l,r,rfl,rfl,rfl,tr,bag,nv,ne,fun i h =>
    (enum i).mp ((Trace.paths g w b tr).1 h)⟩

namespace Summary
variable {B A R : Type} [LinearOrder R]

/-- Recompute incidence after contraction. Restrict the old weak order
to the bag and the carried edge names, even across ties. -/
def project (z : Summary B A E) {C J : Type} (f : J → E)
    (p : J → (B ⊕ C) × (B ⊕ C)) : Summary B C J :=
  ⟨z.active,z.covered,fun i x => (p i).1 = x ∨ (p i).2 = x,
    fun i => z.selected (f i), fun i j => z.le (i.map id f) (j.map id f)⟩

omit [LinearOrder E] in
theorem project_pack (a d : B → Prop) (p : E → (B ⊕ A) × (B ⊕ A))
    (sel : E → Prop) (r : B ⊕ E → R) {C J : Type}
    (f : J → E) (q : J → (B ⊕ C) × (B ⊕ C)) :
    (pack a d p sel r).project f q =
      pack a d q (sel ∘ f) (r ∘ Sum.map id f) := by
  refine Summary.ext rfl rfl rfl rfl ?_
  funext i j
  cases i <;> cases j <;> rfl

/-- A maximizing row in a key class can replace any other row in a
continuation whose feasibility and additive offset depend only on that key. -/
theorem replace_optimal {X K : Type} (rows : Set X) (keyOf : X → K)
    (weight : X → ℤ) (allowed : K → Prop) (bonus : K → ℤ)
    (best : X → X) (mem : ∀ x ∈ rows, best x ∈ rows)
    (same : ∀ x ∈ rows, keyOf (best x) = keyOf x)
    (dom : ∀ x ∈ rows, weight x ≤ weight (best x)) (t : ℤ) :
    (∃ x ∈ rows, allowed (keyOf x) ∧ t ≤ weight x + bonus (keyOf x)) ↔
    (∃ x ∈ best '' rows, allowed (keyOf x) ∧ t ≤ weight x + bonus (keyOf x)) := by
  constructor
  · rintro ⟨x,hx,ok,h⟩
    refine ⟨best x,⟨x,hx,rfl⟩,?_⟩
    rw [same x hx]
    exact ⟨ok,h.trans (add_le_add (dom x hx) le_rfl)⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
    exact ⟨_,mem x hx,h⟩

end Summary
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.On.recompress
#print axioms URMForestLift.Reduction.Summary.project_pack
#print axioms URMForestLift.Reduction.Summary.replace_optimal
