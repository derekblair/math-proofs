import MathProofs.HasseJump.BagGuideWork

/-! # Deterministic growth for the second guide test

Start at each undeleted protected mark and add the least new neighbour
at each of `p` steps. A set of size `p+1` detects an oversized component.
The search branches using the first such mark. Only the specification
uses `sideOf`. The finder itself tests edges and never enumerates paths.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

variable {n p t : ℕ} {G : Fin n → Fin n → Bool} {W X Y Z : Area n} {y w : Fin n}

def growFront (G : Fin n → Fin n → Bool) (X Z : Area n) :=
  ((univ \ X) \ Z).filter fun w => ∃ z ∈ Z, G z w = true

def growFrom (G : Fin n → Fin n → Bool) (X : Area n) (y : Fin n) : ℕ → Area n
  | 0 => {y}
  | p+1 =>
    let Z := growFrom G X y p
    let F := growFront G X Z
    if h : F.Nonempty then insert (F.min' h) Z else Z

theorem Grown.inside (g : Grown G Z y) (sub : Z ⊆ univ \ X) :
    Z ⊆ sideOf G univ X y := by
  intro v hv
  refine Detour.mem_sideOf.mpr ⟨sub hv, ?_⟩
  by_cases eq : v = y
  · exact .inl eq
  exact .inr ((g.2 v hv eq).mono sub)

theorem Grown.extend (g : Grown G Z y) (sub : Z ⊆ univ \ X)
    (m : w ∈ growFront G X Z) :
    Grown G (insert w Z) y ∧ insert w Z ⊆ univ \ X ∧ (insert w Z).card = Z.card+1 := by
  obtain ⟨free, z, hz, edge⟩ := mem_filter.mp m
  obtain ⟨off, fresh⟩ := mem_sdiff.mp free
  refine ⟨⟨mem_insert_of_mem g.1, ?_⟩, insert_subset off sub, card_insert_of_notMem fresh⟩
  intro v hv ne
  rcases mem_insert.mp hv with eq | old
  · subst v
    by_cases start : z = y
    · rw [start] at edge
      exact Link.edge edge
    exact ((g.2 z hz start).trans (Link.edge edge) hz).mono (subset_insert _ _)
  exact (g.2 v old ne).mono (subset_insert _ _)

theorem growFrom_spec (off : y ∉ X) (p : ℕ) :
    Grown G (growFrom G X y p) y ∧ growFrom G X y p ⊆ univ \ X ∧
      (growFrom G X y p).card = min (p+1) (sideOf G univ X y).card := by
  induction p with
  | zero =>
    have g : Grown G {y} y :=
      ⟨mem_singleton_self _, fun v hv ne => (ne (mem_singleton.mp hv)).elim⟩
    have sub : ({y} : Area n) ⊆ univ \ X :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, off⟩)
    have low := card_le_card (g.inside sub)
    rw [card_singleton] at low
    exact ⟨g, sub, (card_singleton y).trans (min_eq_left low).symm⟩
  | succ p ih =>
    obtain ⟨g, sub, size⟩ := ih
    let Z := growFrom G X y p
    let F := growFront G X Z
    by_cases h : F.Nonempty
    · obtain ⟨g', sub', size'⟩ := g.extend sub (F.min'_mem h)
      have low := card_le_card (g'.inside sub')
      rw [size'] at low
      have room : p+1 < (sideOf G univ X y).card := by
        by_contra! full
        rw [min_eq_right full] at size
        omega
      change (growFront G X (growFrom G X y p)).Nonempty at h
      simp only [growFrom, dite_eq_left h]
      exact ⟨g', sub', by
        rw [size', size, min_eq_left room.le, min_eq_left (Nat.succ_le_of_lt room)]⟩
    · have full : (sideOf G univ X y).card ≤ Z.card := by
        by_contra! lt
        obtain ⟨v, hv, new, near⟩ := g.step lt
        exact h ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨(Detour.mem_sideOf.mp hv).1, new⟩, near⟩⟩
      have eq := le_antisymm (card_le_card (g.inside sub)) full
      have small : (sideOf G univ X y).card ≤ p+1 :=
        full.trans (size.le.trans (min_le_left _ _))
      change ¬ (growFront G X (growFrom G X y p)).Nonempty at h
      simp only [growFrom, dite_eq_right h]
      exact ⟨g, sub, eq.trans (min_eq_right (Nat.le.step small)).symm⟩

theorem growFrom_eq_sideOf (off : y ∉ X) :
    growFrom G X y n = sideOf G univ X y := by
  obtain ⟨g, sub, size⟩ := growFrom_spec (G := G) off n
  have small : (sideOf G univ X y).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (sideOf G univ X y)
  rw [min_eq_right (Nat.le.step small)] at size
  exact eq_of_subset_of_card_le (g.inside sub) size.ge

def growMarks (G : Fin n → Fin n → Bool) (Y : Area n) (p : ℕ) (X : Area n) :=
  (Y \ X).filter fun y => p < (growFrom G X y p).card

theorem mem_growMarks : y ∈ growMarks G Y p X ↔
    y ∈ Y ∧ y ∉ X ∧ p < (sideOf G univ X y).card := by
  rw [growMarks, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨hy, off⟩, big⟩
    rw [(growFrom_spec (G := G) off p).2.2] at big
    exact ⟨hy, off, (lt_min_iff.mp big).2⟩
  rintro ⟨hy, off, big⟩
  refine ⟨⟨hy, off⟩, ?_⟩
  rw [(growFrom_spec (G := G) off p).2.2]
  exact lt_min_iff.mpr ⟨Nat.lt_succ_self _, big⟩

/-- An empty branch set is a dead end, distinct from finding no violation. -/
def growFind (G : Fin n → Fin n → Bool) (Y : Area n) (p : ℕ) : Finder n :=
  fun X =>
    let M := growMarks G Y p X
    if h : M.Nonempty then some (growFrom G X (M.min' h) p \ Y) else none

theorem growFind_grows (sym : ∀ u v, G u v = G v u) (pos : 0 < p) :
    Grows G Y p (growFind G Y p) := by
  constructor
  · intro X P e
    by_cases h : (growMarks G Y p X).Nonempty
    · simp only [growFind, dite_eq_left h] at e
      obtain ⟨hy, off, big⟩ := mem_growMarks.mp ((growMarks G Y p X).min'_mem h)
      obtain ⟨g, sub, size⟩ := growFrom_spec (G := G) off p
      rw [min_eq_left (Nat.succ_le_of_lt big)] at size
      exact ⟨_, hy, off, _, g.spread sym (by rw [size]; omega), size, sub,
        (Option.some.inj e).symm, big⟩
    simp only [growFind, dite_eq_right h] at e
    contradiction
  · rintro X ⟨y, hy, off, big⟩
    have h : (growMarks G Y p X).Nonempty := ⟨y, mem_growMarks.mpr ⟨hy, off, big⟩⟩
    simp [growFind, h]

def growSets (G : Fin n → Fin n → Bool) (W : Area n) (t p : ℕ) :=
  secondSets W t fun Y => growFind G Y p

theorem growSets_iff (sym : ∀ u v, G u v = G v u) (pos : 0 < p) :
    (growSets G W t p).Nonempty ↔ Second G W t p :=
  secondSets_iff (find := fun Y => growFind G Y p) (fun _ _ => growFind_grows sym pos)

def growVisits (G : Fin n → Fin n → Bool) (W : Area n) (t p : ℕ) :=
  forestVisits W t fun Y => growFind G Y p

theorem growVisits_le (sym : ∀ u v, G u v = G v u) (pos : 0 < p) :
    growVisits G W t p ≤ 2 ^ W.card * ((t+1)*(p+1)^t) :=
  forestVisits_le (find := fun Y => growFind G Y p) (fun _ _ => growFind_grows sym pos)

end HasseJump.Frontier.Detour.Guide
