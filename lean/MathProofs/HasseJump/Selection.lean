import MathProofs.HasseJump.Counting
import Mathlib.Order.Interval.Finset.Nat

/-!
# Labelable selections and the greatest number of bumps

A *selection* is a Boolean relation `S` on the elements: the arcs required to be bumps. For a
relation `cov` of arcs it is *feasible* when it is inside `cov`, at most one selected arc enters
and at most one leaves every element, and some labeling `lam : X → ℕ` is equal on the selected
arcs and strictly increasing on the other arcs of `cov` (`LabelOk`). This is the third form of
the note's path-block lemma, and it is the objective of the dynamic programme.

For the covers of a strict order the feasible selections are exactly what the programme
optimizes: the bump arcs of a dense position map form a feasible selection (`selOf_feasible`),
and every feasible selection is below the bumps of some linear extension
(`feasible_realized`). Hence the greatest size of a feasible selection is the greatest number of
bumps (`exists_feasible_of_maxBumps`, `cardRel_le_maxBumps`).
-/

namespace HasseJump

open Finset
open HasseTreedepth

section Selection

variable {X : Type*} [DecidableEq X] [Fintype X]

/-- The arcs of a Boolean relation. -/
def arcsOf (S : X → X → Bool) : Finset (X × X) := (univ ×ˢ univ).filter fun q => S q.1 q.2

/-- The number of arcs of a Boolean relation. -/
def cardRel (S : X → X → Bool) : ℕ := (arcsOf S).card

/-- The elements that start an arc of `S`. -/
def tailsOf (S : X → X → Bool) : Finset X := (arcsOf S).image Prod.fst

/-- At most one selected arc leaves every element. -/
def OutOk (S : X → X → Bool) : Prop := ∀ x y z, S x y = true → S x z = true → y = z

/-- At most one selected arc enters every element. -/
def InOk (S : X → X → Bool) : Prop := ∀ x y z, S y x = true → S z x = true → y = z

/-- `lam` is equal on the selected arcs of `cov` and strictly increasing on its other arcs. -/
def LabelOk (cov S : X → X → Bool) (lam : X → ℕ) : Prop :=
  ∀ x y, cov x y = true → (S x y = true → lam x = lam y) ∧ (S x y = false → lam x < lam y)

/-- A feasible selection: inside `cov`, degrees at most one, labelable. -/
def Feasible (cov S : X → X → Bool) : Prop :=
  (∀ x y, S x y = true → cov x y = true) ∧ OutOk S ∧ InOk S ∧ ∃ lam, LabelOk cov S lam

/-- The arcs of `S` with both ends in `Y`. -/
def restrict (S : X → X → Bool) (Y : Finset X) : X → X → Bool :=
  fun x y => S x y && decide (x ∈ Y) && decide (y ∈ Y)

omit [Fintype X] in
theorem restrict_eq_true {S : X → X → Bool} {Y : Finset X} {x y : X} :
    restrict S Y x y = true ↔ S x y = true ∧ x ∈ Y ∧ y ∈ Y := by
  simp [restrict, and_assoc]

omit [DecidableEq X] in
theorem mem_arcsOf {S : X → X → Bool} {x y : X} : (x, y) ∈ arcsOf S ↔ S x y = true := by
  simp [arcsOf]

theorem mem_tailsOf {S : X → X → Bool} {x : X} : x ∈ tailsOf S ↔ ∃ y, S x y = true := by
  simp [tailsOf, mem_arcsOf]

/-- The arcs are counted by their tails when at most one arc leaves every element. -/
theorem cardRel_eq_card_tailsOf (S : X → X → Bool) (h : OutOk S) :
    cardRel S = (tailsOf S).card := by
  rw [cardRel, tailsOf, Finset.card_image_of_injOn (s := arcsOf S) (f := Prod.fst)
    (fun p hp q hq he => ?_)]
  rw [Finset.mem_coe] at hp hq
  have hSp := mem_arcsOf.1 hp
  have hSq := mem_arcsOf.1 hq
  have h1 : p.1 = q.1 := he
  have h2 : p.2 = q.2 := h _ _ _ hSp (h1 ▸ hSq)
  exact Prod.ext h1 h2

/-! ### Indices in concatenations, and concatenations of lists -/

section Idx

variable {X : Type*} [DecidableEq X]

theorem idxOf_append_left {a : X} {l₁ l₂ : List X} (h : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  simp only [List.idxOf_append, h, ite_true]

theorem idxOf_append_right {a : X} {l₁ l₂ : List X} (h : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₂.idxOf a + l₁.length := by
  simp only [List.idxOf_append, h, ite_false]

theorem idxOf_pair_left {a b : X} (r : List X) : ([a, b] ++ r).idxOf a = 0 :=
  List.idxOf_cons_self

theorem idxOf_pair_right {a b : X} (hab : a ≠ b) (r : List X) : ([a, b] ++ r).idxOf b = 1 := by
  rw [List.cons_append, List.singleton_append, List.idxOf_cons_ne _ hab, List.idxOf_cons_self]

end Idx

section Flat

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
/-- The concatenation of lists without repetitions that are pairwise disjoint has no
repetition. -/
theorem nodup_flatMap : ∀ (L : List α) (f : α → List β), L.Nodup → (∀ ℓ ∈ L, (f ℓ).Nodup) →
    (∀ p ∈ L, ∀ q ∈ L, p ≠ q → ∀ a ∈ f p, ∀ b ∈ f q, a ≠ b) → (L.flatMap f).Nodup := by
  intro L
  induction L with
  | nil => intro f _ _ _; exact List.nodup_nil
  | cons h t ih =>
    intro f hnd hf hd
    rw [List.flatMap_cons, List.nodup_append]
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
    refine ⟨hf h List.mem_cons_self, ih f h2 (fun ℓ hℓ => hf ℓ (List.mem_cons_of_mem _ hℓ))
      (fun p hp q hq hpq a ha b hb => hd p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
        hpq a ha b hb), fun a ha b hb => ?_⟩
    obtain ⟨q, hq, hb'⟩ := List.mem_flatMap.1 hb
    exact hd h List.mem_cons_self q (List.mem_cons_of_mem _ hq) (fun he => h1 (by rw [he]; exact hq))
      a ha b hb'

/-- In the concatenation of pairwise disjoint lists, an element of an earlier list comes before
an element of a later list. -/
theorem idxOf_flatMap_lt_of_lt : ∀ (L : List α) (f : α → List β) (a b : β) (ℓ ℓ' : α), L.Nodup →
    (∀ p ∈ L, ∀ q ∈ L, p ≠ q → ∀ c ∈ f p, ∀ d ∈ f q, c ≠ d) → ℓ ∈ L → ℓ' ∈ L →
    L.idxOf ℓ < L.idxOf ℓ' → a ∈ f ℓ → b ∈ f ℓ' →
    (L.flatMap f).idxOf a < (L.flatMap f).idxOf b := by
  intro L
  induction L with
  | nil => intro f a b ℓ ℓ' _ _ hmem; exact absurd hmem (List.not_mem_nil)
  | cons h t ih =>
    intro f a b ℓ ℓ' hnd hd hℓ hℓ' hlt ha hb
    rw [List.flatMap_cons]
    by_cases hℓh : ℓ = h
    · subst hℓh
      have hℓ'ℓ : ℓ' ≠ ℓ := by
        intro he
        subst he
        simp at hlt
      have hℓ't : ℓ' ∈ t := (List.mem_cons.1 hℓ').resolve_left hℓ'ℓ
      have hb' : b ∈ t.flatMap f := List.mem_flatMap.2 ⟨ℓ', hℓ't, hb⟩
      have hbf : b ∉ f ℓ := fun hc =>
        hd ℓ' hℓ' ℓ List.mem_cons_self hℓ'ℓ b hb b hc rfl
      rw [idxOf_append_left ha, idxOf_append_right hbf]
      have := idxOf_lt_length ha
      omega
    · have hℓt : ℓ ∈ t := (List.mem_cons.1 hℓ).resolve_left hℓh
      have hℓ'h : ℓ' ≠ h := by
        intro he
        subst he
        rw [List.idxOf_cons_self] at hlt
        exact absurd hlt (Nat.not_lt_zero _)
      have hℓ't : ℓ' ∈ t := (List.mem_cons.1 hℓ').resolve_left hℓ'h
      have hlt' : t.idxOf ℓ < t.idxOf ℓ' := by
        rw [List.idxOf_cons_ne t (Ne.symm hℓh), List.idxOf_cons_ne t (Ne.symm hℓ'h)] at hlt
        exact Nat.succ_lt_succ_iff.mp hlt
      have haf : a ∉ f h := fun hc => hd ℓ hℓ h List.mem_cons_self hℓh a ha a hc rfl
      have hbf : b ∉ f h := fun hc => hd ℓ' hℓ' h List.mem_cons_self hℓ'h b hb b hc rfl
      rw [idxOf_append_right haf, idxOf_append_right hbf]
      have := ih f a b ℓ ℓ' (List.nodup_cons.1 hnd).2
        (fun p hp q hq hpq => hd p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq) hpq)
        hℓt hℓ't hlt' ha hb
      omega

/-- The index of an element of one of the concatenated lists: the blocks before its own, then
the index inside its block. -/
theorem idxOf_flatMap_of_mem : ∀ (L : List α) (f : α → List β) (a : β) (ℓ : α), L.Nodup → ℓ ∈ L →
    (∀ ℓ' ∈ L, ℓ' ≠ ℓ → a ∉ f ℓ') → a ∈ f ℓ →
    (L.flatMap f).idxOf a = ((L.takeWhile (fun x => decide (x ≠ ℓ))).flatMap f).length +
      (f ℓ).idxOf a := by
  intro L
  induction L with
  | nil => intro f a ℓ _ h; exact absurd h (List.not_mem_nil)
  | cons h t ih =>
    intro f a ℓ hnd hℓ hnot ha
    rw [List.flatMap_cons]
    by_cases hℓh : ℓ = h
    · subst hℓh
      have e : List.takeWhile (fun x => decide (x ≠ ℓ)) (ℓ :: t) = [] := by simp
      rw [e, List.flatMap_nil, List.length_nil, zero_add, idxOf_append_left ha]
    · have hhl : h ≠ ℓ := fun he => hℓh he.symm
      have haf : a ∉ f h := hnot h List.mem_cons_self hhl
      have hℓt : ℓ ∈ t := (List.mem_cons.1 hℓ).resolve_left hℓh
      have e : List.takeWhile (fun x => decide (x ≠ ℓ)) (h :: t) =
          h :: List.takeWhile (fun x => decide (x ≠ ℓ)) t := by
        simp [hhl]
      rw [e, List.flatMap_cons, List.length_append, idxOf_append_right haf,
        ih f a ℓ (List.nodup_cons.1 hnd).2 hℓt (fun ℓ' hℓ' hne' =>
          hnot ℓ' (List.mem_cons_of_mem _ hℓ') hne') ha]
      omega

end Flat

/-! ### Lists of a level -/

section Covers

/-- The covers of `lt` as a Boolean relation. -/
def coversB (lt : X → X → Prop) [DecidableRel lt] (x y : X) : Bool := decide (Covers lt x y)

omit [DecidableEq X] in
theorem coversB_eq_true (lt : X → X → Prop) [DecidableRel lt] {x y : X} :
    coversB lt x y = true ↔ Covers lt x y := by
  simp [coversB]

/-- The bump arcs of a position map: the comparable pairs at consecutive positions. -/
def selOf (lt : X → X → Prop) [DecidableRel lt] (pos : X → ℕ) : X → X → Bool :=
  fun x y => decide (pos x + 1 = pos y ∧ lt x y)

omit [DecidableEq X] [Fintype X] in
theorem selOf_eq_true (lt : X → X → Prop) [DecidableRel lt] {pos : X → ℕ} {x y : X} :
    selOf lt pos x y = true ↔ pos x + 1 = pos y ∧ lt x y := by
  simp [selOf]

end Covers

section Chain

variable {lt : X → X → Prop} [IsStrictOrder X lt]

omit [DecidableEq X] [Fintype X] in
theorem not_lt_of_lt {x y : X} (h : lt x y) : ¬ lt y x := fun h' =>
  irrefl_of lt x (trans_of lt h h')

omit [Fintype X] [IsStrictOrder X lt] in
/-- In a list `l₁ ++ z :: l₂` without repetitions, the position of an element tells where it
is. -/
theorem pos_split {z : X} {l₁ l₂ : List X} (hnd : (l₁ ++ z :: l₂).Nodup) {t : X}
    (ht : t ∈ l₁ ++ z :: l₂) :
    (t ∈ l₁ ∧ (l₁ ++ z :: l₂).idxOf t < l₁.length) ∨
    (t = z ∧ (l₁ ++ z :: l₂).idxOf t = l₁.length) ∨
    (t ∈ l₂ ∧ l₁.length < (l₁ ++ z :: l₂).idxOf t) := by
  obtain ⟨h1, h2, hne⟩ := List.nodup_append.mp hnd
  have hzl₁ : z ∉ l₁ := fun hl => hne z hl z List.mem_cons_self rfl
  rcases List.mem_append.1 ht with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [idxOf_append_left h]
    exact idxOf_lt_length h
  · rcases List.mem_cons.1 h with he | h
    · refine Or.inr (Or.inl ⟨he, ?_⟩)
      rw [he, idxOf_append_right hzl₁, List.idxOf_cons_self, zero_add]
    · refine Or.inr (Or.inr ⟨h, ?_⟩)
      have ht1 : t ∉ l₁ := fun hl => hne t hl t (List.mem_cons_of_mem _ h) rfl
      have ht2 : t ≠ z := fun he => (List.nodup_cons.mp h2).1 (he ▸ h)
      rw [idxOf_append_right ht1, List.idxOf_cons_ne _ (Ne.symm ht2)]
      omega

omit [Fintype X] in
/-- **A level lists its elements so that its selected arcs are consecutive.** By strong
induction on the size of the level: a minimal element `x` has no selected predecessor; it is put
first, alone, or with its successor `y` (which is put directly before its own successor). -/
theorem chainList : ∀ (n : ℕ) (Y : Finset X) (S : X → X → Bool), Y.card ≤ n →
    OutOk S → InOk S → (∀ x y, S x y = true → lt x y) →
    ∃ u : List X, u.Nodup ∧ (∀ x, x ∈ u ↔ x ∈ Y) ∧
      ∀ x y, restrict S Y x y = true → u.idxOf x + 1 = u.idxOf y := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y S hcard hout hin hlt
    rcases Y.eq_empty_or_nonempty with hY0 | hYne
    · refine ⟨[], List.nodup_nil, fun x => by rw [hY0]; simp, fun x y hs => ?_⟩
      exact absurd (restrict_eq_true.1 hs).2.1 (by rw [hY0]; simp)
    · have hcardpos : 0 < Y.card := Finset.card_pos.mpr hYne
      have hn : 0 < n := lt_of_lt_of_le hcardpos hcard
      have iha : ∀ Y' : Finset X, Y'.card + 1 ≤ Y.card →
          ∃ u : List X, u.Nodup ∧ (∀ x, x ∈ u ↔ x ∈ Y') ∧
            ∀ x y, restrict S Y' x y = true → u.idxOf x + 1 = u.idxOf y := by
        intro Y' hY'
        exact ih (n - 1) (by omega) Y' S (by omega) hout hin hlt
      obtain ⟨x, hxmin⟩ := minimals_nonempty (lt := lt) hYne
      have hxY : x ∈ Y := (mem_minimals.1 hxmin).1
      have hmin : ∀ z ∈ Y, ¬ lt z x := (mem_minimals.1 hxmin).2
      have hnopred : ∀ z ∈ Y, S z x = false := by
        intro z hz
        match h : S z x with
        | false => rfl
        | true => exact absurd (hlt z x h) (hmin z hz)
      by_cases hsucc : ∃ y ∈ Y, S x y = true
      · obtain ⟨y, hyY, hy⟩ := hsucc
        have hxy : x ≠ y := fun he => irrefl_of lt y (he ▸ hlt x y hy)
        have hIny : ∀ p, S p y = true → p = x := fun p hp => hin y p x hp hy
        have hcard2 : 2 ≤ Y.card := by
          have h2 := Finset.card_le_card
            (Finset.insert_subset hyY (by simpa using hxY) : (insert y {x} : Finset X) ⊆ Y)
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hxy]), Finset.card_singleton] at h2
          exact h2
        have hcard' : ((Y.erase x).erase y).card + 1 ≤ Y.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨fun he => hxy he.symm, hyY⟩),
            Finset.card_erase_of_mem hxY]
          omega
        obtain ⟨u', hnd', hmem', hcons'⟩ := iha ((Y.erase x).erase y) hcard'
        have hmemu' : ∀ t, t ∈ u' ↔ (t ∈ Y ∧ t ≠ x ∧ t ≠ y) := by
          intro t
          rw [hmem' t, Finset.mem_erase, Finset.mem_erase]
          tauto
        have hXY : ∀ t ∈ ({x, y} : Finset X), t ∉ u' := by
          intro t ht huh
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact ((hmemu' t).1 huh).2.1 rfl
          · exact ((hmemu' t).1 huh).2.2 (List.mem_singleton.1 ht)
        have hmemu : ∀ t ∈ u', t ∉ [x, y] := by
          intro t ht h
          rcases List.mem_cons.1 h with rfl | h
          · exact ((hmemu' t).1 ht).2.1 rfl
          · exact ((hmemu' t).1 ht).2.2 (List.mem_singleton.1 h)
        by_cases hzsucc : ∃ z ∈ Y, S y z = true
        · obtain ⟨z, hzY, hz⟩ := hzsucc
          have hzx : z ≠ x := fun he => not_lt_of_lt (hlt x y hy) (he ▸ hlt y z hz)
          have hzy : z ≠ y := fun he => irrefl_of lt z (he ▸ hlt y z hz)
          have hInz : ∀ p, S p z = true → p = y := fun p hp => hin z p y hp hz
          obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((hmemu' z).2 ⟨hzY, hzx, hzy⟩)
          obtain ⟨hl₁, hzl₂, hne⟩ := List.nodup_append.mp hnd'
          have hxl₁ : x ∉ l₁ := fun h => hXY x (by simp) (List.mem_append.2 (Or.inl h))
          have hyl₁ : y ∉ l₁ := fun h => hXY y (by simp) (List.mem_append.2 (Or.inl h))
          have hzl₁ : z ∉ l₁ := fun h => hne z h z List.mem_cons_self rfl
          have hzl : z ∉ [x, y] := by
            intro h
            rcases List.mem_cons.1 h with he | h
            · exact hzx he
            · exact hzy (List.mem_singleton.1 h)
          refine ⟨l₁ ++ ([x, y] ++ z :: l₂), ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hl₁, List.nodup_append.2 ⟨List.nodup_cons.2 ⟨
              (List.mem_singleton (a := x) (b := y)).not.2 hxy, List.nodup_singleton y⟩,
              hzl₂, fun a ha b hb hab => ?_⟩, fun a ha b hb hab => ?_⟩
            · have hb' : b ∈ l₁ ++ z :: l₂ := List.mem_append.2 (Or.inr hb)
              rw [hab] at ha
              rcases List.mem_cons.1 ha with hbx | ha
              · exact hXY x (Finset.mem_insert.2 (Or.inl rfl)) (hbx ▸ hb')
              · exact hXY y (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl)))
                  ((List.mem_singleton.1 ha) ▸ hb')
            · rcases List.mem_append.1 hb with hb | hb
              · have hb' : b ∈ l₁ ++ z :: l₂ := by
                  rw [← hab]; exact List.mem_append.2 (Or.inl ha)
                rcases List.mem_cons.1 hb with hbx | hb
                · refine hXY b ?_ hb'
                  rw [hbx]; exact Finset.mem_insert.2 (Or.inl rfl)
                · refine hXY b ?_ hb'
                  rw [List.mem_singleton.1 hb]
                  exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))
              · refine hne a ha b hb ?_
                rw [hab]
          · intro t
            constructor
            · intro ht
              rcases List.mem_append.1 ht with h | ht
              · exact ((hmemu' t).1 (List.mem_append.2 (Or.inl h))).1
              rcases List.mem_append.1 ht with ht | h
              · rcases List.mem_cons.1 ht with rfl | ht
                · exact hxY
                · exact (List.mem_singleton.1 ht) ▸ hyY
              · rcases List.mem_cons.1 h with rfl | h
                · exact hzY
                · exact ((hmemu' t).1 (List.mem_append.2 (Or.inr (List.mem_cons_of_mem _ h)))).1
            · intro ht
              by_cases htx : t = x
              · exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl
                  (List.mem_cons.2 (Or.inl htx)))))
              by_cases hty : t = y
              · exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl
                  (List.mem_cons.2 (Or.inr (List.mem_singleton.2 hty))))))
              by_cases htz : t = z
              · exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr
                  (List.mem_cons.2 (Or.inl htz)))))
              · have hm : t ∈ l₁ ++ z :: l₂ := (hmemu' t).2 ⟨ht, htx, hty⟩
                rcases List.mem_append.1 hm with h | h
                · exact List.mem_append.2 (Or.inl h)
                · rcases List.mem_cons.1 h with he | h
                  · exact absurd he htz
                  · exact List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inr
                      (List.mem_cons.2 (Or.inr h)))))
          · intro p q hsq
            obtain ⟨hS, hp, hq⟩ := restrict_eq_true.1 hsq
            have hidx : ∀ t ∈ l₁ ++ z :: l₂,
                (t ∈ l₁ ∧ (l₁ ++ z :: l₂).idxOf t < l₁.length ∧
                  (l₁ ++ ([x, y] ++ z :: l₂)).idxOf t = (l₁ ++ z :: l₂).idxOf t) ∨
                ((t = z ∨ t ∈ l₂) ∧ l₁.length ≤ (l₁ ++ z :: l₂).idxOf t ∧
                  (l₁ ++ ([x, y] ++ z :: l₂)).idxOf t = (l₁ ++ z :: l₂).idxOf t + 2) := by
              intro t ht
              rcases List.mem_append.1 ht with h | h
              · refine Or.inl ⟨h, ?_, ?_⟩
                · rw [idxOf_append_left h]; exact idxOf_lt_length h
                · rw [idxOf_append_left h, idxOf_append_left h]
              · have ht1 : t ∉ l₁ := by
                  intro hl
                  rcases List.mem_cons.1 h with he | h
                  · exact hzl₁ (by rw [← he]; exact hl)
                  · exact hne t hl t (List.mem_cons_of_mem _ h) rfl
                have ht2 : t ∉ [x, y] := hmemu t (List.mem_append.2 (Or.inr h))
                refine Or.inr ⟨?_, ?_, ?_⟩
                · rcases List.mem_cons.1 h with he | h
                  · exact Or.inl he
                  · exact Or.inr h
                · rcases pos_split hnd' ht with ⟨hc, _⟩ | ⟨_, hc⟩ | ⟨_, hc⟩
                  · exact absurd hc ht1
                  · omega
                  · omega
                · rw [idxOf_append_right ht1, idxOf_append_right ht2, idxOf_append_right ht1]
                  simp only [List.length_cons, List.length_nil]
                  omega
            by_cases hpx : p = x
            · have hqy : q = y := (hout x y q hy (hpx ▸ hS)).symm
              subst hpx; subst hqy
              rw [idxOf_append_right hxl₁, idxOf_pair_left, idxOf_append_right hyl₁,
                idxOf_pair_right hxy]
              omega
            by_cases hpy : p = y
            · have hqz : q = z := (hout y z q hz (hpy ▸ hS)).symm
              subst hpy; subst hqz
              have e3 : (l₁ ++ ([x, p] ++ q :: l₂)).idxOf q = l₁.length + 2 := by
                rw [idxOf_append_right hzl₁, List.cons_append, List.singleton_append,
                  List.idxOf_cons_ne _ (Ne.symm hzx), List.idxOf_cons_ne _ (Ne.symm hzy),
                  List.idxOf_cons_self]
                omega
              rw [idxOf_append_right hyl₁, idxOf_pair_right hxy, e3]
              omega
            have hqy : q ≠ y := fun he => hpx (hIny p (he ▸ hS))
            have hqx : q ≠ x := by
              intro he
              rw [he] at hS
              rw [hnopred p hp] at hS
              exact Bool.noConfusion hS
            have hp' : p ∈ l₁ ++ z :: l₂ := (hmemu' p).2 ⟨hp, hpx, hpy⟩
            have hq' : q ∈ l₁ ++ z :: l₂ := (hmemu' q).2 ⟨hq, hqx, hqy⟩
            have hcons := hcons' p q (restrict_eq_true.2 ⟨hS,
              Finset.mem_erase.2 ⟨hpy, Finset.mem_erase.2 ⟨hpx, hp⟩⟩,
              Finset.mem_erase.2 ⟨hqy, Finset.mem_erase.2 ⟨hqx, hq⟩⟩⟩)
            rcases hidx p hp' with ⟨hpl₁, hp2, hpidx⟩ | ⟨hpz, hp2, hpidx⟩
            · rcases hidx q hq' with ⟨_, hq2, hqidx⟩ | ⟨_, hq2, hqidx⟩
              · rw [hpidx, hqidx]; exact hcons
              · have hqs : q = z := by
                  have h2 : (l₁ ++ z :: l₂).idxOf q = l₁.length := by omega
                  rcases pos_split hnd' hq' with ⟨_, hc2⟩ | ⟨hc, _⟩ | ⟨_, hc2⟩
                  · exact absurd hc2 (by omega)
                  · exact hc
                  · exact absurd hc2 (by omega)
                exact absurd (hInz p (by rw [← hqs]; exact hS)) hpy
            · rcases hidx q hq' with ⟨_, hq2, hqidx⟩ | ⟨_, _, hqidx⟩
              · rw [hpidx, hqidx]; omega
              · rw [hpidx, hqidx]; omega
        · have hzsucc : ∀ r ∈ Y, S y r ≠ true := fun r hr h => absurd ⟨r, hr, h⟩ hzsucc
          refine ⟨[x, y] ++ u', ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.nodup_cons.2 ⟨(List.mem_singleton (a := x) (b := y)).not.2 hxy,
              List.nodup_singleton y⟩, hnd', fun a ha b hb hab => ?_⟩
            rcases List.mem_cons.1 ha with hax | ha
            · exact hXY x (by simp) (by rw [← hax, hab]; exact hb)
            · exact hXY y (by simp) (by rw [← List.mem_singleton.1 ha, hab]; exact hb)
          · intro t
            rw [List.cons_append, List.singleton_append]
            constructor
            · intro ht
              rcases List.mem_cons.1 ht with rfl | ht
              · exact hxY
              · rcases List.mem_cons.1 ht with rfl | ht
                · exact hyY
                · exact ((hmemu' t).1 ht).1
            · intro ht
              by_cases htx : t = x
              · exact List.mem_cons.2 (Or.inl htx)
              by_cases hty : t = y
              · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl hty)))
              · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr ((hmemu' t).2 ⟨ht, htx, hty⟩))))
          · intro p q hsq
            obtain ⟨hS, hp, hq⟩ := restrict_eq_true.1 hsq
            by_cases hpx : p = x
            · have hqy : q = y := (hout x y q hy (hpx ▸ hS)).symm
              subst hpx; subst hqy
              rw [idxOf_pair_left, idxOf_pair_right hxy]
            have hpy : p ≠ y := by
              intro he
              rw [he] at hS
              exact hzsucc q hq hS
            have hqy : q ≠ y := fun he => hpx (hIny p (he ▸ hS))
            have hqx : q ≠ x := by
              intro he
              rw [he] at hS
              rw [hnopred p hp] at hS
              exact Bool.noConfusion hS
            have hp' : p ∈ u' := (hmemu' p).2 ⟨hp, hpx, hpy⟩
            have hq' : q ∈ u' := (hmemu' q).2 ⟨hq, hqx, hqy⟩
            have hcons := hcons' p q (restrict_eq_true.2 ⟨hS,
              Finset.mem_erase.2 ⟨hpy, Finset.mem_erase.2 ⟨hpx, hp⟩⟩,
              Finset.mem_erase.2 ⟨hqy, Finset.mem_erase.2 ⟨hqx, hq⟩⟩⟩)
            rw [idxOf_append_right (hmemu p hp'), idxOf_append_right (hmemu q hq')]
            omega
      · have hsucc : ∀ q ∈ Y, S x q ≠ true := fun q hq h => absurd ⟨q, hq, h⟩ hsucc
        obtain ⟨u', hnd', hmem', hcons'⟩ := iha (Y.erase x) (by
          rw [Finset.card_erase_of_mem hxY]; omega)
        have hmemu' : ∀ t, t ∈ u' ↔ (t ∈ Y ∧ t ≠ x) := by
          intro t
          rw [hmem' t, Finset.mem_erase]
          tauto
        refine ⟨x :: u', List.nodup_cons.2 ⟨fun h => (hmemu' x).1 h |>.2 rfl, hnd'⟩,
          fun t => ?_, ?_⟩
        · rw [List.mem_cons, hmemu' t]
          constructor
          · rintro (rfl | h)
            · exact hxY
            · exact h.1
          · intro ht
            by_cases htx : t = x
            · exact Or.inl htx
            · exact Or.inr ⟨ht, htx⟩
        · intro p q hsq
          obtain ⟨hS, hp, hq⟩ := restrict_eq_true.1 hsq
          have hpx : p ≠ x := by
            intro he
            rw [he] at hS
            exact hsucc q hq hS
          have hqx : q ≠ x := by
            intro he
            rw [he] at hS
            rw [hnopred p hp] at hS
            exact Bool.noConfusion hS
          have hcons := hcons' p q (restrict_eq_true.2 ⟨hS, Finset.mem_erase.2 ⟨hpx, hp⟩,
            Finset.mem_erase.2 ⟨hqx, hq⟩⟩)
          rw [List.idxOf_cons_ne _ (Ne.symm hpx), List.idxOf_cons_ne _ (Ne.symm hqx)]
          omega


/-! ### The bump arcs of a position map are feasible -/

omit [DecidableEq X] [Fintype X] in
/-- Two positions with the same value have the same element. -/
theorem place_eq {pos : X → ℕ} {n : ℕ} (hsurj : ∀ t < n, ∃ a, pos a = t) {a b : ℕ}
    (ha : a < n) (hb : b < n) (h : a = b) : place pos hsurj ⟨a, ha⟩ = place pos hsurj ⟨b, hb⟩ := by
  subst h
  rfl

omit [DecidableEq X] in
/-- **Any subset of the bump arcs of a dense position map forms a feasible selection.** The labeling counts,
for every element, the selected arcs that end at or before its position, and subtracts this
count from the position: a bump arc ties its ends, and along an unselected cover the positions
increase by more than the number of bump arcs in between, since otherwise the cover would
contain an intermediate element, or would itself be a bump. -/
theorem subset_selOf_feasible [DecidableRel lt] {pos : X → ℕ} {n : ℕ} (hinj : Function.Injective pos)
    (hsurj : ∀ t < n, ∃ a, pos a = t) (hbnd : ∀ a, pos a < n)
    (hres : ∀ a b, lt a b → pos a < pos b)
    {S : X → X → Bool} (hsucc : ∀ x y, S x y = true → pos x + 1 = pos y ∧ lt x y) :
    Feasible (coversB lt) S := by
  classical
  have hout : OutOk S := fun x y z hy hz => hinj (by
    have h1 := (hsucc x y hy).1
    have h2 := (hsucc x z hz).1
    omega)
  have hin : InOk S := fun x y z hy hz => hinj (by
    have h1 := (hsucc y x hy).1
    have h2 := (hsucc z x hz).1
    omega)
  have hsub : ∀ x y, S x y = true → coversB lt x y = true := by
    intro x y hy
    obtain ⟨h1, h2⟩ := hsucc x y hy
    refine (coversB_eq_true lt).2 ⟨h2, fun z hz1 hz2 => ?_⟩
    have p1 := hres x z hz1
    have p2 := hres z y hz2
    omega
  refine ⟨hsub, hout, hin, ?_⟩
  set c : ℕ → ℕ := fun t => ((arcsOf S).filter fun q => pos q.2 ≤ t).card with hc
  have hinj' : ∀ t : ℕ, Set.InjOn (fun q : X × X => pos q.1)
      ↑((arcsOf S).filter fun q => pos q.2 ≤ t) := fun t p hp q hq he => by
    rw [Finset.mem_coe] at hp hq
    have hp1 := mem_arcsOf.1 (Finset.mem_filter.1 hp).1
    have hq1 := mem_arcsOf.1 (Finset.mem_filter.1 hq).1
    have h1 : p.1 = q.1 := hinj he
    exact Prod.ext h1 (hout p.1 p.2 q.2 hp1 (h1 ▸ hq1))
  have hctails : ∀ t : ℕ, ((arcsOf S).filter fun q => pos q.2 ≤ t).card =
      (Finset.image (fun q : X × X => pos q.1)
        ((arcsOf S).filter fun q => pos q.2 ≤ t)).card :=
    fun t => (Finset.card_image_of_injOn (hinj' t)).symm
  have hcbound : ∀ t : ℕ, c t ≤ t := by
    intro t
    show ((arcsOf S).filter fun q => pos q.2 ≤ t).card ≤ t
    rw [hctails]
    calc (Finset.image (fun q : X × X => pos q.1)
          ((arcsOf S).filter fun q => pos q.2 ≤ t)).card
        ≤ (Finset.range t).card := Finset.card_le_card (fun i hi => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi
          rw [Finset.mem_range]
          obtain ⟨h3, _⟩ := hsucc q.1 q.2 (mem_arcsOf.1 (Finset.mem_filter.1 hq).1)
          have h2 := (Finset.mem_filter.1 hq).2
          omega)
      _ = t := Finset.card_range t
  have hcmono : ∀ t t' : ℕ, t ≤ t' → c t ≤ c t' := fun t t' h => Finset.card_le_card
    (Finset.subset_iff.2 fun q hq => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hq).1, by
      have := (Finset.mem_filter.1 hq).2; omega⟩)
  have hcsplit : ∀ t t' : ℕ, t ≤ t' → c t' = c t +
      ((arcsOf S).filter fun q => t < pos q.2 ∧ pos q.2 ≤ t').card := by
    intro t t' h
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (arcsOf S).filter fun q => pos q.2 ≤ t') (fun q : X × X => pos q.2 ≤ t)
    simp only [hc]
    have e1 : ((arcsOf S).filter fun q => pos q.2 ≤ t').filter
        (fun q => pos q.2 ≤ t) = (arcsOf S).filter fun q => pos q.2 ≤ t := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    have e2 : {q ∈ (arcsOf S).filter fun q => pos q.2 ≤ t' | ¬pos q.2 ≤ t} =
        (arcsOf S).filter fun q => t < pos q.2 ∧ pos q.2 ≤ t' := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h4, h5⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    rw [e1, e2] at hcard
    omega
  set lam : X → ℕ := fun x => pos x - c (pos x) with hlam
  refine ⟨lam, fun x y hcov => ?_⟩
  simp only [hlam]
  have hxy : Covers lt x y := (coversB_eq_true lt).1 hcov
  have hpxy : pos x < pos y := hres x y hxy.1
  by_cases hselxy : S x y = true
  · have h1 : pos x + 1 = pos y := (hsucc x y hselxy).1
    have hsingle : ((arcsOf S).filter fun q => pos x < pos q.2 ∧ pos q.2 ≤ pos x + 1) =
        {(x, y)} := by
      ext q
      rw [Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro ⟨hq, hq2, h3⟩
        obtain ⟨h5, _⟩ := hsucc q.1 q.2 (mem_arcsOf.1 hq)
        exact Prod.ext (hinj (show pos q.1 = pos x by omega)) (hinj (show pos q.2 = pos y by omega))
      · rintro rfl
        show _ ∧ (pos x < pos y ∧ pos y ≤ pos x + 1)
        exact ⟨mem_arcsOf.2 hselxy, by omega, by omega⟩
    have hstep := hcsplit (pos x) (pos x + 1) (by omega)
    rw [hsingle, Finset.card_singleton, h1] at hstep
    refine ⟨fun _ => ?_, fun h => by rw [hselxy] at h; exact Bool.noConfusion h⟩
    have hcx := hcbound (pos x)
    omega
  · refine ⟨fun hs => absurd hs hselxy, ?_⟩
    obtain ⟨d, hPy, hd1⟩ : ∃ d, pos x + d = pos y ∧ 1 ≤ d := ⟨pos y - pos x, ⟨by omega, by omega⟩⟩
    have hyb : pos y < n := hbnd y
    set pl : ℕ → X := fun t => if h : t < n then place pos hsurj ⟨t, h⟩ else x with hpl
    have hplpos : ∀ t (ht : t < n), pos (pl t) = t := by
      intro t ht
      show pos (if h : t < n then place pos hsurj ⟨t, h⟩ else x) = t
      split
      · exact pos_place hsurj _
      · exact absurd ht (by assumption)
    have hpleq : ∀ a (ha : pos a < n), pl (pos a) = a := fun a ha => hinj (hplpos _ ha)
    have hAcard : ((arcsOf S).filter fun q => pos x ≤ pos q.1 ∧ pos q.1 < pos x + d).card
        < d := by
      by_contra hcon
      have hdA : d ≤ ((arcsOf S).filter fun q => pos x ≤ pos q.1 ∧
          pos q.1 < pos x + d).card := le_of_not_gt hcon
      set A := (arcsOf S).filter fun q => pos x ≤ pos q.1 ∧ pos q.1 < pos x + d with hA
      have hIcard : (Finset.image (fun q : X × X => pos q.1) A).card = A.card :=
        Finset.card_image_of_injOn (fun p hp q hq he => by
          rw [Finset.mem_coe] at hp hq
          have hp1 := mem_arcsOf.1 (Finset.mem_filter.1 hp).1
          have hq1 := mem_arcsOf.1 (Finset.mem_filter.1 hq).1
          have h1 : p.1 = q.1 := hinj he
          exact Prod.ext h1 (hout p.1 p.2 q.2 hp1 (h1 ▸ hq1)))
      have hIsub : Finset.image (fun q : X × X => pos q.1) A ⊆
          Finset.Icc (pos x) (pos x + d - 1) := by
        intro i hi
        obtain ⟨q, hq, hqi⟩ := Finset.mem_image.1 hi
        have hqi' : pos q.1 = i := hqi
        rw [Finset.mem_Icc]
        obtain ⟨_, h4⟩ := Finset.mem_filter.1 hq
        omega
      have hIeq : Finset.image (fun q : X × X => pos q.1) A = Finset.Icc (pos x) (pos x + d - 1) :=
        Finset.eq_of_subset_of_card_le hIsub (le_trans (le_of_eq (Nat.card_Icc _ _)) (by omega))
      have hstep : ∀ i (hi : i < d), S (pl (pos x + i)) (pl (pos x + i + 1)) = true := by
        intro i hi
        have hmem : pos x + i ∈ Finset.image (fun q : X × X => pos q.1) A := by
          rw [hIeq, Finset.mem_Icc]
          omega
        obtain ⟨q, hq, hqi⟩ := Finset.mem_image.1 hmem
        have hqi' : pos q.1 = pos x + i := hqi
        have hS1 := mem_arcsOf.1 (Finset.mem_filter.1 hq).1
        obtain ⟨h3, h4⟩ := hsucc q.1 q.2 hS1
        have e1 : pl (pos x + i) = q.1 := by
          rw [← hqi']
          exact hpleq q.1 (by omega)
        have e2 : pl (pos x + i + 1) = q.2 := by
          rw [show pos x + i + 1 = pos q.2 by omega]
          exact hpleq q.2 (by omega)
        rw [e1, e2]
        exact hS1
      have hchain : ∀ (k i : ℕ), i + k < n → (∀ m < k, lt (pl (i + m)) (pl (i + m + 1))) →
          ∀ j, 1 ≤ j → j ≤ k → lt (pl i) (pl (i + j)) := by
        intro k
        induction k with
        | zero => intro i _ _ j h1 h2; omega
        | succ k ihk =>
          intro i hk hsteps j h1 hj
          by_cases hjk : j ≤ k
          · exact ihk i (by omega) (fun m hm => hsteps m (by omega)) j h1 hjk
          · have hj' : j = k + 1 := by omega
            subst hj'
            by_cases hk0 : k = 0
            · subst hk0; exact hsteps 0 (by omega)
            · have h9 := ihk i (by omega) (fun m hm => hsteps m (by omega)) k (by omega) (by omega)
              have h10 := hsteps k (by omega)
              show lt (pl i) (pl (i + k + 1))
              exact trans_of lt h9 h10
      rcases Nat.lt_or_ge d 2 with hd2 | hd2
      · have h1 := hstep 0 (by omega)
        have h2 : pos x + 0 + 1 = pos y := by omega
        have e2 : pl (pos x + 0 + 1) = y := by
          rw [h2]
          exact hpleq y (hbnd y)
        rw [Nat.add_zero, hpleq x (hbnd x), e2] at h1
        exact hselxy h1
      · have hz1 : lt x (pl (pos x + 1)) := by
          have h := hchain 1 (pos x) (by omega) (fun m hm => (hsucc _ _ (hstep m (by omega))).2)
            1 (by omega) (by omega)
          rw [hpleq x (hbnd x)] at h
          exact h
        have hz2 : lt (pl (pos x + 1)) y := by
          have h := hchain (d - 1) (pos x + 1) (by omega)
            (fun m hm => by
              have h3 := (hsucc _ _ (hstep (m + 1) (by omega))).2
              rw [show pos x + (m + 1) = pos x + 1 + m by omega] at h3
              exact h3)
            (d - 1) (by omega) (by omega)
          rw [show pos x + 1 + (d - 1) = pos y by omega, hpleq y (hbnd y)] at h
          exact h
        exact (hxy.2 _ hz1 hz2).elim

    have hcdiff := hcsplit (pos x) (pos x + d) (by omega)
    have hAeq : ((arcsOf S).filter fun q => pos x < pos q.2 ∧ pos q.2 ≤ pos x + d) =
        (arcsOf S).filter fun q => pos x ≤ pos q.1 ∧ pos q.1 < pos x + d := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h3, h4⟩
        obtain ⟨h5, _⟩ := hsucc q.1 q.2 (mem_arcsOf.1 h1)
        exact ⟨h1, by omega⟩
      · rintro ⟨h1, h4, h5⟩
        obtain ⟨h6, _⟩ := hsucc q.1 q.2 (mem_arcsOf.1 h1)
        exact ⟨h1, by omega⟩
    rw [hAeq] at hcdiff
    have hcx := hcbound (pos x)
    rw [← hPy]
    omega

omit [DecidableEq X] in
theorem selOf_feasible [DecidableRel lt] {pos : X → ℕ} {n : ℕ} (hinj : Function.Injective pos)
    (hsurj : ∀ t < n, ∃ a, pos a = t) (hbnd : ∀ a, pos a < n)
    (hres : ∀ a b, lt a b → pos a < pos b) :
    Feasible (coversB lt) (selOf lt pos) := by
  exact subset_selOf_feasible hinj hsurj hbnd hres (fun _ _ h => (selOf_eq_true lt).1 h)

/-! ### Every feasible selection is realized -/

/-- **Every feasible selection is below the bumps of a linear extension.** The extension lists
the levels of a labeling in increasing order, each level by `chainList`. -/
theorem feasible_witness [DecidableRel lt] {S : X → X → Bool} (hF : Feasible (coversB lt) S) :
    ∃ w, w ∈ exts lt univ ∧ (∀ x y, S x y = true → selOf lt (posUnder w) x y = true) ∧
      cardRel S ≤ bumps lt w := by
  classical
  obtain ⟨hsub, hout, hin, ⟨lam, hlab⟩⟩ := hF
  have hlt : ∀ x y, S x y = true → lt x y := fun x y h =>
    ((coversB_eq_true lt).1 (hsub x y h)).1
  rcases Finset.univ.eq_empty_or_nonempty (α := X) with h0 | hne
  · have h2 : ∀ x : X, x ∈ ([] : List X) ↔ x ∈ (Finset.univ : Finset X) := by
      intro x
      rw [h0]
      exact iff_of_false (List.not_mem_nil (a := x)) (Finset.notMem_empty x)
    have hext : IsExt lt univ ([] : List X) :=
      ⟨List.nodup_nil, h2, List.Pairwise.nil⟩
    have hcard : cardRel S = 0 := by
      rw [cardRel, arcsOf, h0]; simp
    exact ⟨[], mem_exts.2 hext, fun x => False.elim (List.not_mem_nil ((h2 x).2 (mem_univ x))), by rw [hcard]; simp⟩
  · have himgne : (univ.image lam).Nonempty := Finset.image_nonempty.2 hne
    obtain ⟨m, hle⟩ : ∃ m, ∀ x : X, lam x ≤ m :=
      ⟨(univ.image lam).max' himgne, fun x => Finset.le_max' _ _ (Finset.mem_image.2 ⟨x, mem_univ x, rfl⟩)⟩
    have hchoice : ∀ ℓ : ℕ, ∃ u : List X, u.Nodup ∧ (∀ x, x ∈ u ↔ lam x = ℓ) ∧
        ∀ x y, S x y = true → lam x = ℓ → u.idxOf x + 1 = u.idxOf y := by
      intro ℓ
      by_cases hne' : (univ.filter fun a => lam a = ℓ).Nonempty
      · obtain ⟨u, h1, h2, h3⟩ := chainList (univ.filter fun a => lam a = ℓ).card
          (univ.filter fun a => lam a = ℓ) S (le_refl _) hout hin hlt
        refine ⟨u, h1, fun x => ?_, fun x y hs hlam => h3 x y (restrict_eq_true.2 ⟨hs, ?_, ?_⟩)⟩
        · rw [h2 x]; simp
        · exact Finset.mem_filter.2 ⟨mem_univ x, hlam⟩
        · exact Finset.mem_filter.2 ⟨mem_univ y, by
            rw [← (hlab x y (hsub x y hs)).1 hs]
            exact hlam⟩
      · have hno : ∀ x, lam x ≠ ℓ := fun x h =>
          Finset.ne_empty_of_mem (Finset.mem_filter.2 ⟨mem_univ x, h⟩)
            (Finset.not_nonempty_iff_eq_empty.1 hne')
        exact ⟨[], List.nodup_nil, fun x => by simp [hno x], fun x y hs hlam => (hno x hlam).elim⟩
    choose u hu using hchoice
    set w : List X := (List.range (m + 1)).flatMap u with hw
    have hmemu : ∀ (ℓ : ℕ) (x : X), x ∈ u ℓ ↔ lam x = ℓ := fun ℓ x => (hu ℓ).2.1 x
    have hdisj : ∀ p ∈ List.range (m + 1), ∀ q ∈ List.range (m + 1), p ≠ q → ∀ a ∈ u p, ∀ b ∈ u q,
        a ≠ b := by
      intro p _ q _ hpq a ha b hb hab
      rw [hmemu p a] at ha
      rw [hmemu q b] at hb
      exact hpq (by rw [← ha, ← hb, hab])
    have hndw : w.Nodup := nodup_flatMap _ u List.nodup_range (fun ℓ _ => (hu ℓ).1) hdisj
    have hwmem : ∀ x : X, x ∈ w := fun x =>
      List.mem_flatMap.2 ⟨lam x, List.mem_range.2 (by have := hle x; omega), (hmemu _ x).2 rfl⟩
    have hidxF : ∀ (ℓ : ℕ) (a : X), ℓ ≤ m → a ∈ u ℓ →
        w.idxOf a = List.length
            (((List.range (m + 1)).takeWhile (fun x => decide (x ≠ ℓ))).flatMap u) +
          (u ℓ).idxOf a := by
      intro ℓ a hℓ ha
      exact idxOf_flatMap_of_mem _ u a ℓ List.nodup_range (List.mem_range.2 (Nat.lt_succ_of_le hℓ))
        (fun ℓ' _ hne' h => by
          rw [hmemu ℓ' a] at h
          rw [hmemu ℓ a] at ha
          exact hne' (by rw [← ha, h])) ha
    have hidxSame : ∀ (ℓ : ℕ) (a b : X), ℓ ≤ m → a ∈ u ℓ → b ∈ u ℓ →
        (w.idxOf a < w.idxOf b ↔ (u ℓ).idxOf a < (u ℓ).idxOf b) := by
      intro l a b hl ha hb
      have e1 := hidxF l a hl ha
      have e2 := hidxF l b hl hb
      rw [e1, e2]
      omega
    have hidxLt : ∀ (ℓ ℓ' : ℕ), ℓ ≤ m → ℓ < ℓ' → ℓ' ≤ m → ∀ a b : X, a ∈ u ℓ → b ∈ u ℓ' →
        w.idxOf a < w.idxOf b := by
      intro ℓ ℓ' hℓ hlt' hℓ' a b ha hb
      refine idxOf_flatMap_lt_of_lt _ u a b ℓ ℓ' List.nodup_range hdisj
        (List.mem_range.2 (Nat.lt_succ_of_le hℓ)) (List.mem_range.2 (Nat.lt_succ_of_le hℓ')) ?_ ha hb
      rw [idxOf_of_getElem? List.nodup_range (by rw [List.length_range]; omega)
          (List.getElem?_range (Nat.lt_succ_of_le hℓ)),
        idxOf_of_getElem? List.nodup_range (by rw [List.length_range]; omega)
          (List.getElem?_range (Nat.lt_succ_of_le hℓ'))]
      exact hlt'
    have hext : ∀ a b : X, Covers lt a b → w.idxOf a < w.idxOf b := by
      intro a b hab
      obtain ⟨htie, hstrict⟩ := hlab a b ((coversB_eq_true lt).2 hab)
      have ha : a ∈ u (lam a) := (hmemu _ a).2 rfl
      have hb : b ∈ u (lam b) := (hmemu _ b).2 rfl
      by_cases hsel : S a b = true
      · have hlam : lam a = lam b := htie hsel
        have hcons := (hu (lam a)).2.2 a b hsel rfl
        have hb' : b ∈ u (lam a) := by rw [hlam]; exact hb
        have hs := hidxSame (lam a) a b (hle a) ha hb'
        rw [hs]
        omega
      · have hfalse : S a b = false := by
          cases hb : S a b
          · rfl
          · exact absurd hb hsel
        have hlam : lam a < lam b := hstrict hfalse
        exact hidxLt (lam a) (lam b) (hle a) hlam (hle b) a b ha hb
    have hpw : w.Pairwise (fun a b => ¬ Covers lt b a) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij hcov
      have h1 := hext w[j] w[i] hcov
      have e1 : w.idxOf w[j] = j := idxOf_of_getElem? hndw hj (List.getElem?_eq_getElem hj)
      have e2 : w.idxOf w[i] = i := idxOf_of_getElem? hndw hi (List.getElem?_eq_getElem hi)
      rw [e1, e2] at h1
      omega
    have hwext : w ∈ exts lt univ :=
      mem_exts.2 ⟨hndw, fun x => by simp [hwmem x], (pairwise_covers_iff hndw hwmem).1 hpw⟩
    have hadj : ∀ x y, S x y = true → w.idxOf x + 1 = w.idxOf y := by
      intro x y hy
      have hlam : lam x = lam y := (hlab x y (hsub x y hy)).1 hy
      have hcons := (hu (lam x)).2.2 x y hy rfl
      have hx' : x ∈ u (lam x) := (hmemu _ x).2 rfl
      have hy' : y ∈ u (lam x) := by rw [hlam]; exact (hmemu _ y).2 rfl
      have hx'' := hidxF (lam x) x (hle x) hx'
      have hy'' := hidxF (lam x) y (hle x) hy'
      omega
    refine ⟨w, hwext, fun x y hy => (selOf_eq_true lt).2 ⟨hadj x y hy, hlt x y hy⟩, ?_⟩
    have hsbump : tailsOf S ⊆ bumpStarts lt w := by
      intro x hx
      obtain ⟨y, hy⟩ := mem_tailsOf.1 hx
      rw [bumpStarts, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hwmem x, y, ((nextOf_eq_some_iff hndw).2 ⟨hwmem x, hwmem y, hadj x y hy⟩), hlt x y hy⟩
    calc cardRel S = (tailsOf S).card := cardRel_eq_card_tailsOf S hout
      _ ≤ (bumpStarts lt w).card := Finset.card_le_card hsbump
      _ = bumps lt w := (bumps_eq_card_filter hndw).symm

theorem feasible_realized [DecidableRel lt] {S : X → X → Bool} (hF : Feasible (coversB lt) S) :
    ∃ w, w ∈ exts lt univ ∧ cardRel S ≤ bumps lt w := by
  obtain ⟨w, hw, _, h⟩ := feasible_witness hF
  exact ⟨w, hw, h⟩

/-- **Some feasible selection has the greatest number of bumps**: the bump arcs of an optimal
extension. -/
theorem exists_feasible_of_maxBumps [DecidableRel lt] :
    ∃ S, Feasible (coversB lt) S ∧ cardRel S = maxBumps (R := lt) univ := by
  obtain ⟨w, hw, hbumps⟩ := maxBumps_mem (R := lt) (exts_nonempty (lt := lt))
  have h := pos_of_mem_exts hw
  have hF := selOf_feasible (lt := lt) (pos := posUnder w) h.1.1 h.1.2.1 h.1.2.2 h.2
  refine ⟨selOf lt (posUnder w), hF, ?_⟩
  have e : tailsOf (selOf lt (posUnder w)) = bumpSet lt (posUnder w) := by
    ext x
    rw [mem_tailsOf, bumpSet, Finset.mem_filter]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨mem_univ x, y, ((selOf_eq_true lt).1 hy)⟩
    · rintro ⟨-, y, h1, h2⟩
      exact ⟨y, (selOf_eq_true lt).2 ⟨h1, h2⟩⟩
  rw [cardRel_eq_card_tailsOf _ hF.2.1, e,
    ← bumps_eq_card (mem_exts.1 hw).1 (fun x => ((mem_exts.1 hw).2.1 x).2 (mem_univ x)), hbumps]

/-- **Every feasible selection is below the greatest number of bumps.** -/
theorem cardRel_le_maxBumps [DecidableRel lt] {S : X → X → Bool} (hF : Feasible (coversB lt) S) :
    cardRel S ≤ maxBumps (R := lt) univ := by
  obtain ⟨w, hw, hle⟩ := feasible_realized hF
  exact hle.trans (bumps_le_maxBumps hw)

end Chain


end Selection

end HasseJump
