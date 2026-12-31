import MathProofs.HasseJump.BagDetourSearch

/-! # Recovering separators with short private paths

The family contains the sets of internal vertices of paths between
two fixed terminals. A private path for x meets the separator only
at x. The finder need not list paths, choose canonical paths or have
any particular tie rule. The final separation test is unrestricted
in path length.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ}

def Avoids (P X : Area n) : Prop := ∀ x ∈ P, x ∉ X

def Separates (path : Area n → Prop) (S : Area n) : Prop :=
  ∀ P, path P → ∃ x ∈ P, x ∈ S

/-- Applied together with separation. A path avoiding the other
members of the separator must then pass through x itself. -/
def Witnesses (path : Area n → Prop) (L : ℕ) (S : Area n) : Prop :=
  ∀ x ∈ S, ∃ P, path P ∧ P.card ≤ L ∧ Avoids P (S.erase x)

structure Finds (path : Area n → Prop) (L : ℕ) (find : Finder n) : Prop where
  reports : ∀ X P, find X = some P → path P ∧ P.card ≤ L ∧ Avoids P X
  detects : ∀ X P, path P → P.card ≤ L → Avoids P X → find X ≠ none

variable {path : Area n → Prop} {find : Finder n} {S X : Area n} {k L : ℕ}

theorem Finds.bounded (h : Finds path L find) : Bounded find L :=
  fun X P e => (h.reports X P e).2.1

theorem Finds.stop (h : Finds path L find) (cut : Separates path S) :
    find S = none := by
  cases e : find S with
  | none => rfl
  | some P =>
    obtain ⟨valid,_,avoid⟩ := h.reports S P e
    obtain ⟨x,mx,xs⟩ := cut P valid
    exact (avoid x mx xs).elim

theorem Witnesses.visible (w : Witnesses path L S) (sub : X ⊂ S) :
    ∃ P, path P ∧ P.card ≤ L ∧ Avoids P X := by
  have miss : ∃ x ∈ S, x ∉ X := by
    by_contra! incl
    exact sub.2 fun _ hx => incl _ hx
  obtain ⟨x,hx,nx⟩ := miss
  obtain ⟨P,ok,small,avoids⟩ := w x hx
  refine ⟨P,ok,small,fun y hy inX => avoids y hy (mem_erase.mpr ⟨?_,sub.1 inX⟩)⟩
  intro eq
  exact nx (eq ▸ inX)

theorem Witnesses.minimal (w : Witnesses path L S) (sub : X ⊂ S) :
    ¬ Separates path X := by
  intro cut
  obtain ⟨P,ok,_,avoids⟩ := w.visible sub
  obtain ⟨x,hx,inX⟩ := cut P ok
  exact avoids x hx inX

theorem Finds.witnesses_iff (h : Finds path L find) :
    Witnesses path L S ↔ ∀ x ∈ S, find (S.erase x) ≠ none := by
  constructor
  · intro w x hx
    obtain ⟨P,ok,small,avoids⟩ := w x hx
    exact h.detects _ P ok small avoids
  intro seen x hx
  cases e : find (S.erase x) with
  | none => exact (seen x hx e).elim
  | some P => exact ⟨P,h.reports _ P e⟩

/-- Restoring one deleted vertex at a time is enough to test the
condition used along all partial search branches leading to S. -/
theorem Finds.target_iff (h : Finds path L find) (cut : Separates path S) :
    Target find S ↔ Witnesses path L S := by
  constructor
  · intro t
    refine h.witnesses_iff.mpr fun x hx => ?_
    have sub : S.erase x ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨erase_subset _ _,fun eq => ?_⟩
      have mx : x ∈ S.erase x := eq.symm ▸ hx
      exact (mem_erase.mp mx).1 rfl
    obtain ⟨P,e,_⟩ := t.hit _ sub
    rw [e]
    exact fun v => by cases v
  intro w
  refine ⟨h.stop cut,fun X sub => ?_⟩
  obtain ⟨P,ok,small,avoids⟩ := w.visible sub
  cases e : find X with
  | none => exact (h.detects X P ok small avoids e).elim
  | some Q =>
    obtain ⟨valid,_,away⟩ := h.reports X Q e
    obtain ⟨x,hx,inS⟩ := cut Q valid
    exact ⟨Q,rfl,x,mem_sdiff.mpr ⟨hx,away x hx⟩,inS⟩

/-- Check true disconnection as well as the short restoration paths.
A search leaf may have failed to find a path only because it was long. -/
def kept (find : Finder n) (test : Area n → Bool) (k : ℕ) :=
  (search find k ∅).filter fun S => test S = true ∧ ∀ x ∈ S, find (S.erase x) ≠ none

theorem mem_kept (h : Finds path L find) {test : Area n → Bool}
    (exactTest : ∀ X, test X = true ↔ Separates path X) :
    S ∈ kept find test k ↔ S.card ≤ k ∧ Separates path S ∧ Witnesses path L S := by
  rw [kept,mem_filter,exactTest,← h.witnesses_iff]
  constructor
  · rintro ⟨mem,cut,w⟩
    have size := (sound mem).2.1
    rw [card_empty,zero_add] at size
    exact ⟨size,cut,w⟩
  rintro ⟨sz,cut,w⟩
  exact ⟨complete ((h.target_iff cut).mpr w) sz,cut,w⟩

theorem card_kept (h : Finds path L find) (test : Area n → Bool) (k : ℕ) :
    (kept find test k).card ≤ (max 1 L)^k := by
  have cap : Bounded find (max 1 L) :=
    fun X P e => (h.bounded X P e).trans (le_max_right _ _)
  exact (card_le_card (filter_subset _ _)).trans
    (card_search cap (le_max_left _ _) k ∅)

end HasseJump.Frontier.Detour
