import MathProofs.TomarPencil.Singletons

/-! Sum the nine quota identities with weights 1,8,...,8^8. An
undirected link contributes the sum of its endpoint weights or nothing.
The subset-sum test below only uses the forward implication. -/
namespace TomarPencil.Tiles.Ledger
open Finset

def wt (i : Cell) : ℕ := 8^i.val
def cost (e : Edge) := wt e.1 + wt e.2
def scale (m : ℕ) := total fun i => if m.testBit i.val then wt i else 0
def target := 3 * total wt
def free (t : List ℕ) (e : Edge) :=
  t.all fun m => !(m.testBit e.1.val && m.testBit e.2.val)

/-- The same possible links as in places, with the largest weights first. -/
def order : List Edge :=
  [(3,8),(1,8),(5,7),(3,7),(2,7),(0,7),(5,6),(4,6),(2,6),(1,6),
   (1,5),(0,5),(2,4),(2,3),(1,3)]

def links (t : List ℕ) := order.filter (free t)
theorem order_mem : ∀ i : Edge, i ∈ order ↔ i ∈ places := by decide +kernel

theorem links_mem {t : List ℕ} {i j : Cell} (h : (i,j) ∈ places) (v : free t (i,j)) :
    (i,j) ∈ links t := List.mem_filter.mpr ⟨(order_mem _).mpr h,v⟩

theorem links_nd (t) : (links t).Nodup := by
  unfold links
  exact List.Nodup.filter _ (by decide)

def maxCost (l : List Edge) := (l.map cost).sum

def accepts : List Edge → ℕ → Bool
  | [], s => s == 0
  | e :: l, s =>
    (decide (s ≤ maxCost l) && accepts l s) ||
    (decide (cost e ≤ s) && accepts l (s - cost e))

theorem accepts_sum (l : List Edge) (c : Edge → ℕ) (h : ∀ e, c e ≤ 1) :
    let s := (l.map (fun e => cost e * c e)).sum
    s ≤ maxCost l ∧ accepts l s = true := by
  induction l with
  | nil => simp [accepts,maxCost]
  | cons e l ih =>
    dsimp only at ih ⊢
    rw [List.map_cons,List.sum_cons,accepts,Bool.or_eq_true]
    have eq : maxCost (e::l) = cost e + maxCost l := by simp [maxCost]
    rw [eq]
    rcases Nat.eq_zero_or_pos (c e) with w|w
    · rw [w,mul_zero,zero_add]
      exact ⟨ih.1.trans (Nat.le_add_left ..),Or.inl (Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true ih.1,ih.2⟩)⟩
    rw [le_antisymm (h e) w,mul_one]
    refine ⟨Nat.add_le_add_left ih.1 _,Or.inr (Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (Nat.le_add_right ..),?_⟩)⟩
    rw [Nat.add_sub_cancel_left]; exact ih.2

theorem cost_sum (t : List ℕ) (c : Cell → Cell → ℕ)
    (sym : ∀ i j, c i j = c j i) (lim : ∀ i j, c i j ≤ 1)
    (off : ∀ i, c i i = 0)
    (inList : ∀ i j, i < j → c i j ≠ 0 → (i,j) ∈ links t) :
    accepts (links t) (∑ i, wt i * ∑ j, c i j) = true := by
  let f (i j : Cell) := if i < j then cost (i,j) * c i j else 0
  let g (i j : Cell) := if i < j then wt j * c j i else 0
  have step (i j) : wt i * c i j + g i j = f i j + g j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp only [f,g,h,not_lt.mpr h.le,ite_true,ite_false,cost,add_mul,sym j i,add_zero]
    · subst j; simp [f,g,off]
    simp [f,g,h,not_lt.mpr h.le]
  have e : (∑ i, wt i * ∑ j, c i j) = ∑ i, ∑ j, f i j := by
    apply Nat.add_right_cancel (m := ∑ i, ∑ j, g i j)
    conv => rhs; arg 2; rw [sum_comm]
    simp only [mul_sum,← sum_add_distrib,step]
  let C (a : Edge) := c a.1 a.2
  have eq : ∑ i, ∑ j, f i j =
      ((links t).map (fun a => cost a * C a)).sum := by
    rw [← List.sum_toFinset _ (links_nd t),← Fintype.sum_prod_type' f]
    symm
    apply sum_subset_zero_on_sdiff (subset_univ _)
    · rintro ⟨i,j⟩ h
      have w := (mem_sdiff.mp h).2
      unfold f
      split
      · rename_i v
        rw [show c i j = 0 by by_contra n; exact w (List.mem_toFinset.mpr (inList i j v n)),mul_zero]
      rfl
    rintro ⟨i,j⟩ h
    have lt := (show ∀ a ∈ places, a.1 < a.2 by decide) (i,j)
      ((order_mem _).mp (List.mem_filter.mp (List.mem_toFinset.mp h)).1)
    exact (ite_eq_left lt).symm
  rw [e,eq]
  exact (accepts_sum _ C (fun _ => lim _ _)).2

end TomarPencil.Tiles.Ledger
