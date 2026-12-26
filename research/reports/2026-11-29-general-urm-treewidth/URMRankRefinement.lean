import Mathlib

open Relation

namespace URMRankRefinement

variable {V E A B C : Type*} [LinearOrder A] [LinearOrder B] [LinearOrder C]

def Earlier (r : E → A) (nonmatch : E → Bool) (priority : E → C)
    (e f : E) : Prop :=
  r f < r e ∨ (r e = r f ∧
    ((nonmatch e = true ∧ nonmatch f = false) ∨
     (nonmatch e = nonmatch f ∧ priority f < priority e)))

def edgeMin (left right : E → V) (rank : V → A) (e : E) : A :=
  min (rank (left e)) (rank (right e))

def edgeTie (left right : E → V) (rank : V → A) (tie : V → B) (e : E) : B :=
  if rank (left e) < rank (right e) then tie (left e)
  else if rank (right e) < rank (left e) then tie (right e)
  else min (tie (left e)) (tie (right e))

def RefinedEarlier (r : E → A) (s : E → B)
    (nonmatch : E → Bool) (priority : E → C) (e f : E) : Prop :=
  r f < r e ∨ (r e = r f ∧
    (s f < s e ∨ (s e = s f ∧
     ((nonmatch e = true ∧ nonmatch f = false) ∨
      (nonmatch e = nonmatch f ∧ priority f < priority e)))))

/-- Refining a primary rank does not introduce earlier edges at a matching
target, provided the tie subdivision of other matched pairs respects the old
tertiary priority. No restriction on nonmatching edges' tie subdivision. -/
theorem earlier_subset (r : E → A) (s : E → B)
    (nonmatch : E → Bool) (priority : E → C) {f : E}
    (hf : nonmatch f = false)
    (hm : ∀ e, nonmatch e = false → r e = r f →
      s f < s e → priority f < priority e) :
    ∀ e, RefinedEarlier r s nonmatch priority e f → Earlier r nonmatch priority e f := by
  intro e h
  rcases h with h | ⟨hr, hs | ⟨_, hp⟩⟩
  · exact Or.inl h
  · right
    refine ⟨hr, ?_⟩
    cases he : nonmatch e
    · exact Or.inr ⟨hf.symm, hm e he hr hs⟩
    · exact Or.inl ⟨rfl, hf⟩
  · exact Or.inr ⟨hr, hp⟩

/-- If each matched pair gets one shared subrank, then the premise on edge
subranks reduces to the declared ordering of the matched pair classes. -/
theorem edgeEarlier_subset (left right : E → V) (rank : V → A) (tie : V → B)
    (nonmatch : E → Bool) (priority : E → C)
    (hpair : ∀ e, nonmatch e = false →
      rank (left e) = rank (right e) ∧ tie (left e) = tie (right e))
    {f : E} (hf : nonmatch f = false)
    (hm : ∀ e, nonmatch e = false → rank (left e) = rank (left f) →
      tie (left f) < tie (left e) → priority f < priority e) :
    ∀ e, RefinedEarlier (edgeMin left right rank) (edgeTie left right rank tie)
      nonmatch priority e f → Earlier (edgeMin left right rank) nonmatch priority e f := by
  apply earlier_subset _ _ _ _ hf
  intro e he hr hs
  rcases hpair e he with ⟨hre, hse⟩
  rcases hpair f hf with ⟨hrf, hsf⟩
  exact hm e he (by simpa [edgeMin, ← hre, ← hrf] using hr)
    (by simpa [edgeTie, ← hre, ← hrf, ← hse, ← hsf] using hs)

/-- A pointwise restriction of eligible edges cannot create a path. -/
theorem connectivity_subset {R S : V → V → Prop} (h : ∀ x y, R x y → S x y)
    {u v : V} (p : ReflTransGen R u v) : ReflTransGen S u v := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (h _ _ e)

def Allowed (left right : E → V) (P : E → Prop) (x y : V) : Prop :=
  ∃ e, P e ∧ ((left e = x ∧ right e = y) ∨ (left e = y ∧ right e = x))

theorem survives_refinement (left right : E → V) (rank : V → A) (tie : V → B)
    (nonmatch : E → Bool) (priority : E → C)
    (hpair : ∀ e, nonmatch e = false →
      rank (left e) = rank (right e) ∧ tie (left e) = tie (right e))
    {f : E} (hf : nonmatch f = false)
    (hm : ∀ e, nonmatch e = false → rank (left e) = rank (left f) →
      tie (left f) < tie (left e) → priority f < priority e)
    (h : ¬ ReflTransGen (Allowed left right (fun e =>
      Earlier (edgeMin left right rank) nonmatch priority e f)) (left f) (right f)) :
    ¬ ReflTransGen (Allowed left right (fun e =>
      RefinedEarlier (edgeMin left right rank) (edgeTie left right rank tie)
        nonmatch priority e f)) (left f) (right f) := by
  intro path
  apply h (connectivity_subset (fun x y hxy => ?_) path)
  obtain ⟨e, he, hedge⟩ := hxy
  exact ⟨e, edgeEarlier_subset left right rank tie nonmatch priority hpair hf hm e he, hedge⟩

#print axioms earlier_subset
#print axioms edgeEarlier_subset
#print axioms survives_refinement

end URMRankRefinement
