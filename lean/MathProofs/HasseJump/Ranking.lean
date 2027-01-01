import MathProofs.HasseJump.Contraction

/-! # Ranking a family by conditioned counts

A test reads one decision, for instance membership of an arc in a selection.
Unranking returns the entire terminal fibre, a singleton for separating tests.
-/
namespace HasseJump
open Finset

variable {A : Type*}

def zeroPart (t : A → Bool) (s : Finset A) := s.filter fun x => t x = false
def onePart (t : A → Bool) (s : Finset A) := s.filter fun x => ¬ t x = false

def decisionRank : List (A → Bool) → Finset A → A → ℕ
  | [], _, _ => 0
  | t :: ts, s, x =>
    if t x = false then decisionRank ts (zeroPart t s) x
    else (zeroPart t s).card + decisionRank ts (onePart t s) x

def decisionUnrank : List (A → Bool) → Finset A → ℕ → Finset A
  | [], s, i => if i = 0 then s else ∅
  | t :: ts, s, i =>
    if i < (zeroPart t s).card then decisionUnrank ts (zeroPart t s) i
    else decisionUnrank ts (onePart t s) (i - (zeroPart t s).card)

def Separates (ts : List (A → Bool)) (s : Finset A) :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ t ∈ ts, t x = t y) → x = y

theorem decision_inverse (ts : List (A → Bool)) (s : Finset A) (sep : Separates ts s) :
    (∀ x ∈ s, decisionRank ts s x < s.card ∧
      decisionUnrank ts s (decisionRank ts s x) = {x}) ∧
    ∀ i, i < s.card → ∃ x ∈ s, decisionRank ts s x = i := by
  induction ts generalizing s with
  | nil =>
    have single (x) (hx : x ∈ s) : s = {x} :=
      eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => sep y hy x hx (by simp)⟩
    constructor
    · intro x hx
      simp [single x hx, decisionRank, decisionUnrank]
    · intro i hi
      obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_lt_of_lt hi)
      rw [single x hx, card_singleton] at hi
      exact ⟨x, hx, by simp [decisionRank, show i = 0 by omega]⟩
  | cons t ts ih =>
    have part : (zeroPart t s).card + (onePart t s).card = s.card :=
      card_filter_add_card_filter_not (s := s) (fun x => t x = false)
    have splitSep (u : Finset A) (h : u ⊆ s) (e : ∀ x ∈ u, ∀ y ∈ u, t x = t y) :
        Separates ts u := by
      intro x hx y hy et
      apply sep x (h hx) y (h hy)
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hi
      · exact e _ hx _ hy
      · exact et _ hi
    have l := ih _ (splitSep (zeroPart t s) (filter_subset _ _) (by simp [zeroPart]; grind))
    have r := ih _ (splitSep (onePart t s) (filter_subset _ _) (by simp [onePart]; grind))
    constructor
    · intro x hx
      rw [decisionRank]
      split
      · next h =>
        obtain ⟨lt, eq⟩ := l.1 x (mem_filter.mpr ⟨hx,h⟩)
        exact ⟨by omega, by simp [decisionUnrank, lt, eq]⟩
      · next h =>
        obtain ⟨lt, eq⟩ := r.1 x (mem_filter.mpr ⟨hx,h⟩)
        exact ⟨by omega, by simp [decisionUnrank, eq]⟩
    · intro i hi
      by_cases h : i < (zeroPart t s).card
      · obtain ⟨x,hx,e⟩ := l.2 i h
        obtain ⟨hs,ht⟩ := mem_filter.mp hx
        exact ⟨x, hs, by simp [decisionRank, ht, e]⟩
      · obtain ⟨x,hx,e⟩ := r.2 (i - (zeroPart t s).card) (by omega)
        obtain ⟨hs,ht⟩ := mem_filter.mp hx
        exact ⟨x, hs, by simp [decisionRank, ht, e]; omega⟩

/-- Cover bits distinguish feasible selections, including in a subfamily
restricted to any weight or prefix. -/
theorem cover_separates {X : Type*} (cov : X → X → Bool) (es : List (X × X))
    (all : ∀ x y, cov x y = true → (x,y) ∈ es)
    (s : Finset (X → X → Bool)) (valid : ∀ S ∈ s, Feasible cov S) :
    Separates (es.map fun e (S : X → X → Bool) => S e.1 e.2) s := by
  intro S hs T ht h
  funext x y
  by_cases e : cov x y = true
  · exact h _ (List.mem_map_of_mem (a := (x,y)) (all x y e))
  · have a := (valid S hs).1 x y
    have b := (valid T ht).1 x y
    grind

end HasseJump
