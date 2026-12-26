import MathProofs.HasseJump.Intervals
import MathProofs.HasseJump.CliqueBatch

/-! # Singleton labels in the interval sweep

Process a list from its tail, in nondecreasing order of start time.
Before introducing a vertex, send the previous owner of its label to
the dead colour. It suffices to track labels of intervals still present.
-/

namespace HasseJump.Clique
open Term Finset

variable {V K : Type}

/-- Every disjoint union adds one new vertex on the right. -/
inductive Linear : Term V K → Prop where
  | seed (i : K) : Linear (.empty i)
  | add {t : Term V K} (h : Linear t) (x : V) (i : K) : Linear (.fork t (.leaf x i))
  | rename {t : Term V K} (h : Linear t) (i j : K) : Linear (.paint i j t)
  | join {t : Term V K} (h : Linear t) (i j : K) : Linear (.link i j t)

theorem Linear.batch {t : Term V K} (h : Linear t) (ps : List (K × K)) :
    Linear (links ps t) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact ih.join p.1 p.2

variable [DecidableEq V] [DecidableEq K]

/-- The very same instructions, with symmetric links, forget orientation. -/
theorem symmetric_read (t : Term V K) (x y : V) :
    t.edge false x y ↔ t.edge true x y ∨ t.edge true y x := by
  induction t with
  | empty i => simp [edge]
  | leaf v i => simp [edge]
  | fork l r il ir => simp only [edge,il,ir]; tauto
  | paint i j t ih => exact ih
  | link i j t ih =>
    simp [edge,rect,ih]
    tauto

namespace Sweep

variable (A : Intervals V K)

def introduce (v : V) (t : Term V (Option K)) : Term V (Option K) :=
  fork (paint (some (A.key v)) none t) (leaf v (some (A.key v)))

/-- As long as the interval remains present, its colour identifies its
owner uniquely among *all* vertices introduced so far. -/
def Pins (l : List V) (t : Term V (Option K)) :=
  ∀ u ∈ l, (∀ z ∈ l, A.lo z ≤ A.hi u) →
    ∀ x ∈ l, t.color x = some (A.key u) ↔ x = u

variable {A} {l : List V} {t : Term V (Option K)} {v : V}

theorem introduce_pins (support : ∀ x, x ∈ t.verts ↔ x ∈ l) (pins : Pins A l t)
    (fresh : v ∉ l) (sorted : ∀ y ∈ l, A.lo y ≤ A.lo v) :
    Pins A (v :: l) (introduce A v t) := by
  have newColor : (introduce A v t).color v = some (A.key v) := by
    simp [introduce,color,verts,support,fresh]
  have oldColor (x) (hx : x ∈ l) :
      (introduce A v t).color x = recode (some (A.key v)) none (t.color x) := by
    simp [introduce,color,verts,support,hx]
  intro u hu alive x hx
  rcases List.mem_cons.mp hu with huv | hu
  · subst u
    rcases List.mem_cons.mp hx with hxv | hx
    · subst x
      exact iff_of_true newColor rfl
    · have ne : x ≠ v := fun h => fresh (h ▸ hx)
      rw [oldColor x hx]
      unfold recode
      split
      · simp [ne]
      · next h => simp [h,ne]
  · have ne : v ≠ u := fun e => fresh (e.symm ▸ hu)
    have diff : A.key v ≠ A.key u := fun eq => ne (A.separate v u
      (alive v List.mem_cons_self) ((sorted u hu).trans (A.nonempty v)) eq)
    rcases List.mem_cons.mp hx with hxv | hx
    · subst x
      rw [newColor]
      simp [ne,diff]
    · have old := pins u hu (fun z hz => alive z (List.mem_cons_of_mem _ hz)) x hx
      rw [oldColor x hx,← old]
      unfold recode
      split
      · next eq => simp [eq,diff]
      · exact Iff.rfl

end Sweep
end HasseJump.Clique
