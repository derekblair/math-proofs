import MathProofs.HasseJump.BagGuideChoose
import MathProofs.HasseJump.BagGuideAssemble

/-! # Executable guide recovery without a supplied layout

A failed split or a failed recursive call propagates to the root. In a
successful call each component contributes one child. The layout promise
is needed only to rule out failure. The implementation reads no layout.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n t p : ℕ} {G : Fin n → Fin n → Bool} {U W B S Y D : Area n}

/-- Run each child once, stopping at the first failure. -/
def gather (X : Area n) (f : Area n → Option (GuideTree n)) :
    List (Area n) → Option (GuideTree n)
  | [] => some (.tip X)
  | E :: K => do
    let a ← f E
    let b ← gather X f K
    return .fork X a b

theorem gather_spec (X : Area n) (f : Area n → Option (GuideTree n)) (L : List (Area n)) :
    (gather X f L = none ∧ ∃ D ∈ L, f D = none) ∨
    (gather X f L = some (assemble X (fun D => (f D).getD (.tip ∅)) L) ∧
      ∀ D ∈ L, f D ≠ none) := by
  induction L with
  | nil => exact .inr ⟨rfl, by simp⟩
  | cons E K ih =>
    cases e : f E with
    | none => exact .inl ⟨by simp [gather, e], E, List.mem_cons_self, e⟩
    | some a =>
      rcases ih with ⟨bad,D,hD,fail⟩ | ⟨good,all⟩
      · exact .inl ⟨by simp [gather, e, bad], D, List.mem_cons_of_mem _ hD, fail⟩
      exact .inr ⟨by simp [gather, e, good, assemble], List.forall_mem_cons.mpr ⟨by simp [e],all⟩⟩

def buildGuide (G : Fin n → Fin n → Bool) (t p : ℕ) :
    ℕ → Area n → Area n → Option (GuideTree n)
  | 0, _, _ => none
  | k+1, U, B =>
    if U.card ≤ 4*t+1 then some (.tip U)
    else
      let W := padMarks U B t
      match chooseSplit G U W t p with
      | none => none
      | some (S,Y) =>
        gather (W ∪ S) (fun D => if D ∩ Y = ∅ then buildGuide G t p k (D ∪ S) ((D ∩ W) ∪ S)
          else some (.tip (D ∪ S))) (parts (induced G U) U S)

def Promise (G : Fin n → Fin n → Bool) (U : Area n) (t p : ℕ) :=
  ∃ L, Layout (induced G U) t L U ∧ ∀ C ∈ L, C.card ≤ p

theorem Promise.restrict (h : Promise G U t p) (sub : D ⊆ U) : Promise G D t p := by
  obtain ⟨L,layout,blocks⟩ := h
  obtain ⟨L',small,lay⟩ := Layout.restrict (U' := D) layout blocks
  rw [induced_induced sub, inter_eq_right.mpr sub] at lay
  exact ⟨L',lay,small⟩

def CorrectGuide (G : Fin n → Fin n → Bool) (U B : Area n) (t p : ℕ) :
    Option (GuideTree n) → Prop
  | none => ¬ Promise G U t p
  | some g => g.Usable G t p ∧ g.names = U ∧ B ⊆ g.bag

theorem buildGuide_spec (sym : ∀ u v, G u v = G v u) (pos : 0 < p)
    (k : ℕ) (fuel : U.card < k) (sub : B ⊆ U) (size : B.card ≤ 4*t) :
    CorrectGuide G U B t p (buildGuide G t p k U B) := by
  induction k generalizing U B with
  | zero => omega
  | succ k ih =>
    by_cases small : U.card ≤ 4*t+1
    · rw [buildGuide, ite_eq_left small]
      have ord : U.card ≤ 5*t+1 := by omega
      exact ⟨⟨ord, fun u hu v hv _ => ⟨U, mem_singleton_self _, hu, hv⟩, trivial, Or.inl ord⟩,
        rfl, sub⟩
    let W := padMarks U B t
    obtain ⟨pad, inside, marks⟩ := padMarks_spec sub size (Nat.le_of_not_ge small)
    rw [buildGuide, ite_eq_right small]
    dsimp only
    cases e : chooseSplit G U (padMarks U B t) t p with
    | none =>
      rintro ⟨L,layout,blocks⟩
      have test := Layout.tests layout blocks inside marks
      rw [induced_induced (subset_refl U)] at test
      exact (chooseSplit_none sym pos inside).mp e test
    | some q =>
      rcases q with ⟨S,Y⟩
      have ok := chooseSplit_ok sym pos inside marks e
      let F := residual (induced G U) U S
      let child := fun D : Area n =>
        if D ∩ Y = ∅ then buildGuide G t p k (D ∪ S) ((D ∩ W) ∪ S) else some (.tip (D ∪ S))
      have within (D) (hD : D ∈ F) : D ⊆ U := by
        obtain ⟨v,hv,rfl⟩ := residual_mem hD
        exact sideOf_induced_subset (mem_sdiff.mp hv).1
      have recOK (D) (hD : D ∈ F) (miss : D ∩ Y = ∅) :
          D ∪ S ⊆ U ∧ CorrectGuide G (D ∪ S) ((D ∩ W) ∪ S) t p (child D) := by
        obtain ⟨sm,lt,b,bound⟩ := ok.child inside marks (within D hD) hD miss
        rw [show child D = _ from ite_eq_left miss]
        exact ⟨sm,ih (by omega) b bound⟩
      have mem (D) : D ∈ parts (induced G U) U S ↔ D ∈ F := by
        rw [← List.mem_toFinset, parts_eq]
      change CorrectGuide G U B t p (gather (W ∪ S) child (parts (induced G U) U S))
      rcases gather_spec (W ∪ S) child (parts (induced G U) U S) with
        ⟨bad,D,hD,fail⟩ | ⟨good,all⟩
      · rw [bad, CorrectGuide]
        intro promise
        by_cases miss : D ∩ Y = ∅
        · obtain ⟨sm,r⟩ := recOK D ((mem D).mp hD) miss
          rw [fail, CorrectGuide] at r
          exact r (promise.restrict sm)
        simp [child, miss] at fail
      let f := fun D => (child D).getD (.tip ∅)
      have spec (D) (hD : D ∈ F) : (f D).Linked ∧ (f D).Sized t p (W ∪ S) ∧
          (f D).names = D ∪ S ∧ (f D).Covers (induced G U) ∧ (W ∪ S) ∩ (f D).names ⊆ (f D).bag := by
        by_cases miss : D ∩ Y = ∅
        · obtain ⟨_,r⟩ := recOK D hD miss
          cases a : child D with
          | none => exact (all D ((mem D).mpr hD) a).elim
          | some g =>
            rw [a, CorrectGuide] at r
            obtain ⟨use,names,bound⟩ := r
            have eq : f D = g := by simp [f,a]
            rw [eq]
            refine ⟨use.2.2.1, GuideTree.Sized.root use.1 use.2.2.2, names,
              use.2.1.mono (fun _ _ _ _ h => (induced_iff.mp h).2.2), ?_⟩
            rw [names]
            exact Subset.trans (by intro x hx; simp only [mem_inter,mem_union] at hx ⊢; tauto) bound
        have eq : f D = .tip (D ∪ S) := by simp [f,child,miss]
        rw [eq]
        have priv : (D ∪ S) \ (W ∪ S) ⊆ D := fun _ h =>
          (mem_union.mp (mem_sdiff.mp h).1).resolve_right
            (fun a => (mem_sdiff.mp h).2 (mem_union_right _ a))
        exact ⟨trivial, Or.inr ((card_le_card priv).trans ((ok.2.2 D hD).2 miss)), rfl,
          fun _ hu _ hv _ => ⟨_, mem_singleton_self _, hu, hv⟩, inter_subset_right⟩
      obtain ⟨use,names,bag⟩ := assemble_spec (f := f) (induced_sym sym) inside ok.1
        (bag_size marks ok.2.1) within (parts_nodup _ _ _) (parts_eq _ _ _) spec
      rw [good, CorrectGuide]
      exact ⟨⟨use.1, GuideTree.Covers.induced names.le use.2.1, use.2.2⟩,
        names, (pad.trans subset_union_left).trans_eq bag.symm⟩

def guide (G : Fin n → Fin n → Bool) (t p : ℕ) :=
  buildGuide G t p (n+1) univ ∅

theorem guide_spec (sym : ∀ u v, G u v = G v u) (pos : 0 < p) :
    match guide G t p with
    | none => ∀ L, Layout G t L univ → ¬ (∀ C ∈ L, C.card ≤ p)
    | some g => g.Usable G t p ∧ g.names = univ := by
  have ok := buildGuide_spec (t := t) sym pos (n+1) (U := univ) (B := ∅)
    (by simp) (empty_subset _) (by simp)
  unfold guide
  cases e : buildGuide G t p (n+1) univ ∅ with
  | none =>
    rw [e, CorrectGuide, Promise, induced_univ] at ok
    exact fun L layout blocks => ok ⟨L,layout,blocks⟩
  | some g =>
    rw [e, CorrectGuide] at ok
    exact ⟨ok.1,ok.2.1⟩

end HasseJump.Frontier.Detour.Guide
