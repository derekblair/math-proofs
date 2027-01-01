import MathProofs.HasseJump.BagGuideSelect

/-! # Rounding loads near either end of a capacity interval

The list uses at most twice the adhesion allowance plus two entries,
even at large width. A private part above the allowance receives all
the unused space of its original bag. At most one child at a fork can
receive this extra space.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Slack
open Finset

variable {a r i j p q σ : ℕ}

def loads (a r : ℕ) :=
  ((range (a+1)).filter fun x => x ≤ r) ∪ (range (a+1)).image (r - ·)

theorem mem_loads : i ∈ loads a r ↔ i ≤ r ∧ (i ≤ a ∨ r-a ≤ i) := by
  simp only [loads,mem_union,mem_filter,mem_range,mem_image]
  constructor
  · rintro (⟨_,_⟩ | ⟨x,_,_⟩) <;> omega
  rintro ⟨_,h | h⟩
  · exact Or.inl ⟨by omega,by omega⟩
  exact Or.inr ⟨r-i,by omega,by omega⟩

theorem loads_card (a r : ℕ) : (loads a r).card ≤ 2*(a+1) := by
  rw [loads,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_filter_le _ _).trans_eq (card_range _)) (card_image_le.trans_eq (card_range _)))

theorem spare_mem (h : i ∈ loads a r) : r-i ∈ loads a r := by
  rw [mem_loads] at h ⊢
  omega

/-- Least permitted ceiling on inputs at most the free capacity. -/
def roundUp (a r i : ℕ) := if i ≤ a then i else max i (r-a)

theorem le_roundUp (a r i : ℕ) : i ≤ roundUp a r i := by
  unfold roundUp
  split <;> omega

theorem roundUp_mem (a : ℕ) (fit : i ≤ r) : roundUp a r i ∈ loads a r := by
  rw [mem_loads,roundUp]
  split <;> omega

theorem roundUp_le (h : i ≤ j) (m : j ∈ loads a r) : roundUp a r i ≤ j := by
  rw [mem_loads] at m
  unfold roundUp
  split <;> omega

theorem roundUp_eq (h : i ∈ loads a r) : roundUp a r i = i :=
  Nat.le_antisymm (roundUp_le le_rfl h) (le_roundUp _ _ _)

def reserve (a σ p : ℕ) := p + if a < p then σ else 0

theorem le_reserve (a σ p : ℕ) : p ≤ reserve a σ p := Nat.le_add_right _ _

theorem reserve_mem (eq : r = p+q+σ) (one : a < p → q ≤ a) :
    reserve a σ p ∈ loads a r := by
  rw [mem_loads,reserve]
  split
  · rename_i large
    have := one large
    omega
  omega

theorem reserve_pair (a σ p q : ℕ) : reserve a σ p + q ≤ p+q+σ := by
  unfold reserve
  split <;> omega

theorem fork_le {u x y : ℕ} (one : a < p → q ≤ a)
    (left : x ≤ reserve a σ p) (right : y ≤ reserve a σ q) :
    u+x+y ≤ reserve a σ (u+p+q) := by
  have low : p ≤ a ∨ q ≤ a := by
    by_cases large : a < p
    · exact Or.inr (one large)
    exact Or.inl (le_of_not_gt large)
  unfold reserve at left right ⊢
  split_ifs at left right ⊢ <;> omega

/-- A local transition preserves the original bag's upper bound. -/
structure Step (a K c b i : ℕ) : Prop where
  budget : b ∈ loads a (K-c)
  fits : c+i ≤ K
  lower : i ≤ roundUp a (K-c) i
  allowed : roundUp a (K-c) i ∈ loads a (K-c)
  upper : roundUp a (K-c) i ≤ b

theorem step_of_le {K c b : ℕ} (small : c ≤ K) (m : b ∈ loads a (K-c)) (h : i ≤ b) :
    Step a K c b i := by
  have le := h.trans (mem_loads.mp m).1
  exact ⟨m,by omega,le_roundUp _ _ _,roundUp_mem _ le,roundUp_le h m⟩

theorem fork_step {K c u x y : ℕ} (small : c ≤ K)
    (m : reserve a σ (u+p+q) ∈ loads a (K-c)) (one : a < p → q ≤ a)
    (left : x ≤ reserve a σ p) (right : y ≤ reserve a σ q) :
    Step a K c (reserve a σ (u+p+q)) (u+x+y) :=
  step_of_le small m (fork_le one left right)

end HasseJump.Frontier.Detour.Leaf.Port.Slack
