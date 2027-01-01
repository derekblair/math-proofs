import MathProofs.HasseJump.PairLift

/-!
# Covers and comparisons

In a finite strict order every comparison is a chain of covers (`transGen_covers`). Consequently a
list without repetitions that never places a cover after the element it covers never places any
smaller element after a larger one (`pairwise_covers_iff`), and the linear extensions of a
strict order and of its cover relation are the same (`exts_covers`, `extCount_covers`).
-/

namespace HasseJump

open HasseTreedepth Finset

section Covers

variable {X : Type*} [DecidableEq X] [Fintype X] {lt : X → X → Prop} [DecidableRel lt]

instance [Std.Irrefl lt] : Std.Irrefl (Covers lt) := ⟨fun x h => irrefl_of lt x h.1⟩

instance : DecidableRel (Covers lt) :=
  fun x y => inferInstanceAs (Decidable (lt x y ∧ ∀ z, lt x z → ¬ lt z y))

omit [DecidableEq X] [Fintype X] [DecidableRel lt] in
theorem covers_lt {x y : X} (h : Covers lt x y) : lt x y := h.1

/-- The number of elements strictly between `a` and `b`. -/
def between (a b : X) : ℕ := (univ.filter fun x => lt a x ∧ lt x b).card

omit [DecidableEq X] in
theorem mem_between {a c b : X} : c ∈ univ.filter (fun x => lt a x ∧ lt x b) ↔ lt a c ∧ lt c b := by
  simp only [mem_filter, mem_univ, true_and]

omit [DecidableEq X] in
/-- **Every comparison is a chain of covers.** Induction on the number of elements strictly
between the two. -/
theorem transGen_covers [Std.Irrefl lt] [IsTrans X lt] {a b : X} (h : lt a b) :
    Relation.TransGen (Covers lt) a b := by
  have key : ∀ n : ℕ, ∀ a b : X, lt a b → between (lt := lt) a b < n →
      Relation.TransGen (Covers lt) a b := by
    intro n
    induction n with
    | zero => intro a b _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro a b hlt h
      by_cases hc : Covers lt a b
      · exact Relation.TransGen.single hc
      · obtain ⟨z, hz⟩ : ∃ z, lt a z ∧ lt z b := by
          by_contra hcon
          exact hc ⟨hlt, fun z hz hzb => hcon ⟨z, hz, hzb⟩⟩
        have hzab : z ∈ univ.filter fun x => lt a x ∧ lt x b := by rw [mem_between]; exact hz
        have hza : z ∉ univ.filter (fun x => lt a x ∧ lt x z) := by
          rw [mem_between]; exact fun hzz => irrefl_of lt z hzz.2
        have hzb : z ∉ univ.filter (fun x => lt z x ∧ lt x b) := by
          rw [mem_between]; exact fun hzz => irrefl_of lt z hzz.1
        have h1 : between (lt := lt) a z < between (lt := lt) a b := by
          unfold between
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => mem_between.2 ⟨(mem_between.1 hx).1, trans_of lt (mem_between.1 hx).2 hz.2⟩, ?_⟩
          intro heq
          rw [← heq] at hzab
          exact hza hzab
        have h2 : between (lt := lt) z b < between (lt := lt) a b := by
          unfold between
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => mem_between.2 ⟨trans_of lt hz.1 (mem_between.1 hx).1, (mem_between.1 hx).2⟩, ?_⟩
          intro heq
          rw [← heq] at hzab
          exact hzb hzab
        exact Relation.TransGen.trans (ih a z hz.1 (by omega)) (ih z b hz.2 (by omega))
  exact key (between (lt := lt) a b + 1) a b h (by omega)

/-- A list of the whole type without repetitions places every cover before the element it
covers exactly when it places every smaller element before every larger one. -/
theorem pairwise_covers_iff [Std.Irrefl lt] [IsTrans X lt] {w : List X} (hw : w.Nodup)
    (hm : ∀ x, x ∈ w) :
    w.Pairwise (fun a b => ¬ Covers lt b a) ↔ w.Pairwise (fun a b => ¬ lt b a) := by
  constructor
  · intro hp
    have hres : ∀ x y, Covers lt x y → w.idxOf x < w.idxOf y := by
      intro x y hxy
      by_contra hcon
      have hne : w.idxOf x ≠ w.idxOf y := by
        intro e
        have exy : x = y := (List.idxOf_inj (hm x)).1 e
        subst exy
        exact absurd hxy.1 (irrefl_of lt _)
      have hlt : w.idxOf y < w.idxOf x := by omega
      have hgoal := List.pairwise_iff_getElem.1 hp (i := w.idxOf y) (j := w.idxOf x)
        (idxOf_lt_length (hm y)) (idxOf_lt_length (hm x)) hlt
      rw [List.getElem_idxOf (idxOf_lt_length (hm y))] at hgoal
      rw [List.getElem_idxOf (idxOf_lt_length (hm x))] at hgoal
      exact hgoal hxy
    have hchain : ∀ x y, Relation.TransGen (Covers lt) x y → w.idxOf x < w.idxOf y := by
      intro x y hxy
      induction hxy using Relation.TransGen.trans_induction_on with
      | single hab => exact hres _ _ hab
      | trans _ _ ihab ihbc => exact Nat.lt_trans ihab ihbc
    have hlt : ∀ x y, lt x y → w.idxOf x < w.idxOf y := fun x y hxy => hchain x y (transGen_covers hxy)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    by_contra hcon
    have hlt' : w.idxOf w[j] < w.idxOf w[i] := hlt _ _ hcon
    rw [idxOf_of_getElem? hw hj (List.getElem?_eq_getElem hj),
      idxOf_of_getElem? hw hi (List.getElem?_eq_getElem hi)] at hlt'
    omega
  · intro hp
    exact List.Pairwise.imp (fun h hc => h hc.1) hp

/-- **The linear extensions of a strict order and of its cover relation are the same.** -/
theorem exts_covers [Std.Irrefl lt] [IsTrans X lt] : exts (Covers lt) univ = exts lt univ := by
  ext w
  rw [mem_exts, mem_exts]
  constructor
  · rintro ⟨hnd, hmem, hpw⟩
    exact ⟨hnd, hmem, (pairwise_covers_iff hnd fun x => (hmem x).2 (mem_univ x)).1 hpw⟩
  · rintro ⟨hnd, hmem, hpw⟩
    exact ⟨hnd, hmem, (pairwise_covers_iff hnd fun x => (hmem x).2 (mem_univ x)).2 hpw⟩

theorem extCount_covers [Std.Irrefl lt] [IsTrans X lt] :
    extCount (Covers lt) univ = extCount lt univ := by
  rw [extCount, extCount, exts_covers]

end Covers

end HasseJump
