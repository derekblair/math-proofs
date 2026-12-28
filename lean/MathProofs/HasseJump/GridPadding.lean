import MathProofs.HasseJump.GridClique

/-! # One additional optimum, including the empty-grid convention -/

namespace HasseJump.Clique.Grid
open HasseTreedepth Param
open WeightedCNF (Cliques)

variable (g : GraphCode) (k : ℕ) (pad : Bool)

theorem read_word (a : Line (rule g k pad)) (h : ∀ i, (a.val i).val < g.m) :
    ∃ u, word g k pad u = a := by
  let f : Fin k → Fin g.m := fun i => ⟨_,h i⟩
  have adj (i j : Fin k) (ne : i ≠ j) :
      g.graph.Adj (f i) (f j) ∧ ((i < j ∧ f i < f j) ∨ (j < i ∧ f j < f i)) :=
    ((ordinary g k pad i j (f i) (f j)).mp (a.property i j)).resolve_left (fun e => ne e.1)
  have mono : StrictMono f := fun i j lt =>
    ((adj i j lt.ne).2.resolve_right (fun e => lt.asymm e.1)).2
  exact ⟨⟨f,mono,fun i j ne => (adj i j ne).1⟩,Subtype.ext (funext fun _ => Fin.ext rfl)⟩

theorem unpadded : Function.Bijective (word g k false) := by
  refine ⟨word_injective g k false,fun a => read_word g k false a ?_⟩
  intro i
  have h := a.property i i
  simp only [rule,gate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (h.resolve_left fun e => Bool.false_ne_true e.1.1).1.1

def sentinel : Line (rule g k true) :=
  ⟨fun _ => ⟨g.m,Nat.lt_succ_self _⟩,fun _ _ => by simp [rule,gate]⟩

def padded : Option (Sorted g k) → Line (rule g k true)
  | none => sentinel g k
  | some u => word g k true u

theorem padded_bijective (pos : 0 < k) : Function.Bijective (padded g k) := by
  have ne (u : Sorted g k) : word g k true u ≠ sentinel g k := by
    intro h
    let i : Fin k := ⟨0,pos⟩
    exact (u.val i).isLt.ne (congrArg (fun a : Line (rule g k true) => (a.val i).val) h)
  constructor
  · rintro (_ | u) (_ | v) h
    · rfl
    · exact (ne v h.symm).elim
    · exact (ne u h).elim
    · exact congrArg some (word_injective g k true h)
  · intro a
    by_cases h : ∀ i, (a.val i).val < g.m
    · obtain ⟨u,e⟩ := read_word g k true a h
      exact ⟨some u,e⟩
    · obtain ⟨i,hi⟩ := not_forall.mp h
      refine ⟨none,Subtype.ext (funext fun j => Fin.ext ?_)⟩
      have t := a.property i j
      simp only [rule,gate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at t
      exact (t.resolve_right fun e => hi e.1.1).2.symm

theorem word_count :
    Nat.card (Line (rule g k true)) = Nat.card (Cliques g.graph k) + (if k = 0 then 0 else 1) := by
  classical
  have e := Nat.card_congr (Equiv.ofBijective _ (forget_bijective g k))
  rw [← e]
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl,Nat.add_zero]
    exact Nat.card_congr (Equiv.ofBijective (word g 0 true)
      ⟨word_injective g 0 true,fun a => read_word g 0 true a (fun i => Fin.elim0 i)⟩).symm
  · rw [if_neg hk,← Nat.card_congr (Equiv.ofBijective _ (padded_bijective g k
      (Nat.pos_of_ne_zero hk))),Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
      Fintype.card_option]

theorem board_iff : Nonempty (Board (rule g k false)) ↔ clique.Yes (g,k) := by
  let e := (boardEquiv _ (diagonal g k false)).symm.trans
    ((Equiv.ofBijective _ (unpadded g k)).symm.trans (Equiv.ofBijective _ (forget_bijective g k)))
  exact ⟨fun ⟨p⟩ => ⟨(e p).val,(e p).property⟩,fun ⟨s,h⟩ => ⟨e.symm ⟨s,h⟩⟩⟩

end HasseJump.Clique.Grid
