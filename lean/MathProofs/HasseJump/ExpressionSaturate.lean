import MathProofs.HasseJump.ExpressionFuture
import MathProofs.HasseJump.LinearPins

/-! # Completing every safe colour rectangle

For recognition we may add links early, even when a later union will
repeat them. A single completed representative of a partial colouring
can then serve every compatible future. This need not preserve length.
-/

namespace HasseJump.Clique.Search.Saturated
open Term

variable {n k : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
  {d : Bool} {t u : Term (Fin n) (Fin k)} {f : Future (Fin k)}

abbrev PaintMap (n k : ℕ) := Fin n → Option (Fin k)

def safe (G : Fin n → Fin n → Prop) [DecidableRel G] (c : PaintMap n k)
    (p : Fin k × Fin k) : Bool :=
  decide (p.1 ≠ p.2 ∧ ∀ x y, c x = some p.1 → c y = some p.2 → G x y)

def pairs (G : Fin n → Fin n → Prop) [DecidableRel G] (c : PaintMap n k) :=
  (List.finRange k ×ˢ List.finRange k).filter (safe G c)

theorem pair_iff (c : PaintMap n k) (i j : Fin k) :
    (i,j) ∈ pairs G c ↔ i ≠ j ∧ ∀ x y, c x = some i → c y = some j → G x y := by
  simp [pairs,safe,List.mem_product]

theorem pairs_bound (c : PaintMap n k) : (pairs G c).length ≤ k*k := by
  unfold pairs
  simpa only [List.length_product,List.length_finRange] using
    List.length_filter_le (safe G c) (List.finRange k ×ˢ List.finRange k)

private theorem present {x : Fin n} {i : Fin k} :
    stamp t x = some i ↔ x ∈ t.verts ∧ t.color x = i := by
  by_cases h : x ∈ t.verts <;> simp [stamp,h]

omit [DecidableRel G] in
private theorem supplied (h : Fits d G f t) (irr : ∀ x, ¬ G x x)
    {x y : Fin n} (hx : x ∈ t.verts)
    (e : f (t.color x,t.color y) = true) :
    t.color x ≠ t.color y ∧ ∀ a b, stamp t a = some (t.color x) →
      stamp t b = some (t.color y) → G a b := by
  constructor
  · intro eq
    rw [← eq] at e
    exact irr x ((h.arcs x hx x hx).mpr (.inr e))
  · intro a b ha hb
    obtain ⟨ma,ca⟩ := present.mp ha
    obtain ⟨mb,cb⟩ := present.mp hb
    exact (h.arcs a ma b mb).mpr (.inr (by rwa [ca,cb]))

theorem complete (h : Fits d G f t) (irr : ∀ x, ¬ G x x)
    (sym : d = false → ∀ x y, G x y → G y x) :
    Same t (links (pairs G (stamp t)) t) ∧
    Fits d G (fun _ => false) (links (pairs G (stamp t)) t) := by
  let ps := pairs G (stamp t)
  have ne : ∀ p ∈ ps, p.1 ≠ p.2 := by
    rintro ⟨i,j⟩ m
    exact ((pair_iff (G := G) (stamp t) i j).mp m).1
  have a := links_spec ps ne t h.valid
  refine ⟨⟨a.support,fun x _ => a.colors x⟩,a.valid,?_⟩
  change ∀ x ∈ (links ps t).verts, ∀ y ∈ (links ps t).verts,
    G x y ↔ (links ps t).edge d x y ∨ false = true
  rw [a.support]
  intro x hx y hy
  have good (u v) (hu : u ∈ t.verts) (hv : v ∈ t.verts)
      (m : (t.color u,t.color v) ∈ ps) : G u v :=
    ((pair_iff (G := G) (stamp t) _ _).mp m).2 u v (present.mpr ⟨hu,rfl⟩) (present.mpr ⟨hv,rfl⟩)
  have extra : G x y ↔ t.edge d x y ∨ (t.color x,t.color y) ∈ ps := by
    constructor
    · intro e
      rcases (h.arcs x hx y hy).mp e with old | later
      · exact .inl old
      · exact .inr ((pair_iff (G := G) (stamp t) _ _).mpr (supplied h irr hx later))
    · exact fun e => e.elim (fun z => (h.arcs x hx y hy).mpr (.inl z)) (good x y hx hy)
  simp only [Bool.false_eq_true,or_false]
  cases d with
  | true => rw [a.arcs]; exact extra
  | false =>
    rw [symmetric_read,a.arcs,a.arcs]
    rw [symmetric_read] at extra
    have back := fun m => sym rfl y x (good y x hy hx m)
    tauto

omit [DecidableRel G] in
/-- An exact representative works at every future matrix which the
original term passed. This includes future links within a child. -/
theorem reuse (h : Fits d G f t) (s : Same t u)
    (full : Fits d G (fun _ => false) u) : Fits d G f u := by
  refine ⟨full.valid,?_⟩
  intro x hx y hy
  have eq : G x y ↔ u.edge d x y := by simpa using full.arcs x hx y hy
  have mx : x ∈ t.verts := s.support ▸ hx
  have my : y ∈ t.verts := s.support ▸ hy
  rw [s.colors x mx,s.colors y my]
  exact ⟨fun e => .inl (eq.mp e),fun e => e.elim eq.mpr
    (fun z => (h.arcs x mx y my).mpr (.inr z))⟩

end HasseJump.Clique.Search.Saturated
