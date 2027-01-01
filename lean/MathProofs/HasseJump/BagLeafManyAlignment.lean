import MathProofs.HasseJump.BagLeafWeaveFeed
import MathProofs.HasseJump.BagLeafWeaveRestrict

/-! # Aligning a finite family by total remaining fork count -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
open Finset Guide Interior Interior.Weave Slack Discovery

variable {m n : ℕ} {p q : Fin m → Slot n} {s : Fin m → Target n}

def cost (p : Fin m → Slot n) := ∑ i, weight (p i)

theorem align_all (s : Fin m → Target n) (P : (Fin m → Slot n) → Prop)
    (step : ∀ p q, (∀ i, Matches (p i) (s i)) → (∀ i, Copies (p i) (s i) (q i)) → P q → P p)
    (base : ∀ p, (∀ i, Matches (p i) (s i)) → (∀ i, ¬ Extra (p i) (s i)) → P p)
    (mp : ∀ i, Matches (p i) (s i)) : P p := by
  suffices ∀ d p, cost p < d → (∀ i, Matches (p i) (s i)) → P p from
    this _ _ (Nat.lt_succ_self _) mp
  intro d
  induction d with
  | zero => intros; omega
  | succ d ih =>
    intro a h ma
    by_cases stop : ∀ i, ¬ Extra (a i) (s i)
    · exact base a ma stop
    push Not at stop
    obtain ⟨j,t,u,less,_⟩ := stop
    have each (i) : ∃ b, Copies (a i) (s i) b ∧ weight b ≤ weight (a i) ∧
        (i = j → weight b < weight (a i)) := by
      by_cases e : i = j
      · subst i
        exact ⟨t,u,less.le,fun _ => less⟩
      obtain ⟨b,c,w⟩ := (ma i).wait
      exact ⟨b,c,w,fun z => (e z).elim⟩
    choose b spec using each
    have lt : cost b < cost a :=
      sum_lt_sum (fun i _ => (spec i).2.1) ⟨j,mem_univ _,(spec j).2.2 rfl⟩
    exact step a b ma (fun i => (spec i).1) (ih b (by omega) fun i => (spec i).1.1)

theorem boundaries {a b : Target n} (e : Raises a b) : a.boundary = b.boundary := by
  induction e with
  | tip => rfl
  | fork _ _ _ il ir => simp only [Target.boundary,il,ir]
  | left _ _ ih =>
    rw [Target.boundary,ih]
    simp [Target.boundary]
  | right _ _ ih =>
    rw [Target.boundary,Target.boundary,← ih]
    simp [Target.boundary]

theorem view {A : Area n} {f : Area n → ℕ} (g : GuideTree n) :
    (profile A f g).boundary ⊆ g.names ∩ A := by
  induction g with
  | tip => exact subset_rfl
  | fork W l r il ir =>
    rw [profile,GuideTree.names,union_inter_distrib_right,union_inter_distrib_right]
    unfold pruneAt
    split <;> split <;> simp only [expandAt,Target.boundary,union_empty]
    · exact subset_union_left
    · exact union_subset_union subset_rfl (ir.trans subset_union_right)
    · exact union_subset_union subset_rfl (il.trans subset_union_left)
    exact union_subset_union subset_rfl (union_subset_union il ir)

theorem view_match {A U : Area n} {g : GuideTree n} {f : Area n → ℕ} {x : Slot n}
    (sub : A ⊆ U) (a : Matches x (profile A f g)) :
    (body x).mask ⊆ g.bag ∩ U ∧ (body x).boundary ⊆ g.names ∩ U ∧ load x ≤ f g.bag := by
  have top := a.top
  rw [(profile_top _ _ _).1,(profile_top _ _ _).2] at top
  cases x with
  | none => exact ⟨empty_subset _,empty_subset _,top.2⟩
  | some t =>
    have e : t.boundary = (profile A f g).boundary := by
      generalize profile A f g = b at a ⊢
      cases a with
      | on h => exact boundaries h
    exact ⟨(top.1 t (by simp)).le.trans (inter_subset_inter subset_rfl sub),
      e.le.trans ((view g).trans (inter_subset_inter subset_rfl sub)),top.2⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many.Converse
