import MathProofs.HasseJump.BagLeafShape

/-! # An explicit group budget for pruned shapes

Depth is charged by twice the number of names below a node (including
the node) minus its mask size. On a unary edge the mask must change.
At a genuine fork each child loses at least one name to its sibling.
The two children draw on disjoint sets of fresh boundary names.
-/

namespace HasseJump.Frontier.Detour.Leaf.Shape
open Finset

variable {n : ℕ} {A C N : Area n} {q l r : Shape n}

def mask : Shape n → Area n
  | .pad => ∅
  | .tip C | .fork C _ _ => C

def names : Shape n → Area n
  | .pad => ∅
  | .tip C => C
  | .fork C l r => C ∪ (l.names ∪ r.names)

def groups : Shape n → ℕ
  | .pad => 0
  | .tip _ => 1
  | .fork _ l r => l.groups + r.groups + 1

theorem mask_sub (q : Shape n) : q.mask ⊆ q.names := by
  cases q <;> simp [mask,names]

/-- Every genuine child has a highest occurrence below the parent.
The last clause rules out an unchanged unary step and is automatic
at a binary split with disjoint nonempty fresh sets. -/
def branch (C N : Area n) (q : Shape n) : Bool :=
  decide (C ∩ q.names ⊆ q.mask ∧ (q.names \ C).Nonempty ∧
    (q.names ≠ N ∨ C ≠ q.mask))

def clean : Shape n → Bool
  | .pad | .tip _ => true
  | .fork C l r =>
    let N := C ∪ (l.names ∪ r.names)
    l.clean && r.clean && branch C N l && (decide (r = .pad) || branch C N r) &&
      decide (Disjoint (l.names \ C) (r.names \ C))

def score (q : Shape n) := 2*q.names.card-q.mask.card

def weight (q : Shape n) := max 1 (q.names \ q.mask).card

theorem score_lt (cn : C ⊆ N) (sub : q.names ⊆ N) (ok : branch C N q = true) :
    q.score < 2*N.card-C.card := by
  rw [branch,decide_eq_true_eq] at ok
  have lost := card_sdiff_add_card_eq_card sub
  have change := card_sdiff_add_card_inter C q.names
  have pay : (C \ q.names).card ≤ (N \ q.names).card :=
    card_le_card (sdiff_subset_sdiff cn subset_rfl)
  have shared := card_le_card ok.1
  have own := card_le_card q.mask_sub
  unfold score
  by_cases eq : q.names = N
  · have into : C ⊆ q.mask := by
      intro x hx
      exact ok.1 (mem_inter.mpr ⟨hx,eq.symm ▸ cn hx⟩)
    have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨into,ok.2.2.resolve_left (not_not.mpr eq)⟩)
    rw [eq] at own ⊢
    omega
  have less := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩)
  omega

theorem weight_le (ok : branch C N q = true) : q.weight ≤ (q.names \ C).card := by
  rw [branch,decide_eq_true_eq] at ok
  refine max_le (card_pos.mpr ok.2.1) (card_le_card ?_)
  intro x hx
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨m,fun h => off (ok.1 (mem_inter.mpr ⟨h,m⟩))⟩

theorem branch_groups (cn : C ⊆ N) (sub : q.names ⊆ N) (ok : branch C N q = true)
    (ih : q.groups ≤ q.weight * (q.score + 1)) :
    q.groups ≤ (q.names \ C).card * (2*N.card-C.card) :=
  ih.trans (Nat.mul_le_mul (weight_le ok) (score_lt cn sub ok))

theorem groups_le (ok : q.clean = true) : q.groups ≤ q.weight * (q.score + 1) := by
  induction q with
  | pad => exact Nat.zero_le _
  | tip C =>
    change 1 ≤ _
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
      (by unfold weight; omega) (Nat.succ_ne_zero _))
  | fork C l r il ir =>
    let N := C ∪ (l.names ∪ r.names)
    simp only [clean,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hl,hr⟩,left⟩,right⟩,apart⟩ := ok
    have cn : C ⊆ N := subset_union_left
    have a := branch_groups cn (q := l)
      (fun _ m => mem_union_right _ (mem_union_left _ m)) left (il hl)
    have b : r.groups ≤ (r.names \ C).card * (2*N.card-C.card) := by
      rcases right with e | h
      · subst r
        exact Nat.zero_le _
      exact branch_groups cn (fun _ m => mem_union_right _ (mem_union_right _ m)) h (ir hr)
    have parts : (l.names \ C).card + (r.names \ C).card ≤ (N \ C).card := by
      rw [← card_union_of_disjoint apart]
      apply card_le_card
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_union_left _ (mem_sdiff.mp h).1),
          (mem_sdiff.mp h).2⟩
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_union_right _ (mem_sdiff.mp h).1),
        (mem_sdiff.mp h).2⟩
    have sum := Nat.add_le_add a b
    rw [← Nat.add_mul] at sum
    have total := sum.trans (Nat.mul_le_mul_right _ (parts.trans (le_max_right 1 _)))
    change l.groups + r.groups + 1 ≤ max 1 (N \ C).card * (2*N.card-C.card+1)
    rw [Nat.mul_succ]
    omega

def budget (A : Area n) := max 1 A.card * (2*A.card+1)

theorem groups_budget (ok : q.clean = true) (sub : q.names ⊆ A) : q.groups ≤ budget A := by
  refine (groups_le ok).trans (Nat.mul_le_mul ?_ ?_)
  · exact max_le_max le_rfl (card_le_card (sdiff_subset.trans sub))
  have := card_le_card sub
  unfold score
  omega

end HasseJump.Frontier.Detour.Leaf.Shape
