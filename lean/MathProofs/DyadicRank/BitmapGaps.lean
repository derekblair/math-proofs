import MathProofs.DyadicRank.BitmapTable

/-! Charge forbidden starts to live intervals. A long occupied run
can obstruct many overlapping candidates, but its length enters
only once. These finite sets are used just for the proof. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word)
open Finset
variable {n D : ℕ} {a : Heap n} {u : Array Bool}
variable {lo hi : Ticket n → Word D}

def loss (lo hi : Ticket n → Word D) (k : ℕ) : Option (Ticket n) → ℕ
  | none => 0
  | some t =>
    if (lo t).val < (hi t).val ∧ 0 < k then
      (hi t).val - (lo t).val + (k-1)
    else 0

def barrier (a : Heap n) (lo hi : Ticket n → Word D) (k : ℕ) :=
  ∑ i ∈ range a.book.size, loss lo hi k (slot a i)

private def blocked (lo hi : Ticket n → Word D) (k : ℕ) : Option (Ticket n) → Finset ℕ
  | none => ∅
  | some t =>
    if (lo t).val < (hi t).val ∧ 0 < k then
      Ico ((lo t).val - (k-1)) (hi t).val
    else ∅

private theorem blocked_le (k : ℕ) (s : Option (Ticket n)) :
    (blocked lo hi k s).card ≤ loss lo hi k s := by
  cases s with
  | none => simp [blocked,loss]
  | some t =>
    simp only [blocked,loss]
    split
    · rw [Nat.card_Ico]
      omega
    · simp

theorem Ledger.gap (h : Ledger u (slot a) lo hi) {k : ℕ}
    (hc : barrier a lo hi k + k ≤ u.size) :
    ∃ b, Hole u k b ∧ b ≤ barrier a lo hi k := by
  let bad := fun i => blocked lo hi k (slot a i)
  have hl : ((range a.book.size).biUnion bad).card < (range (barrier a lo hi k+1)).card := by
    rw [card_range]
    apply Nat.lt_succ_of_le
    unfold barrier
    exact card_biUnion_le.trans
      (sum_le_sum fun i _ => blocked_le (lo := lo) (hi := hi) k (slot a i))
  obtain ⟨b,hb,hfree⟩ := exists_mem_notMem_of_card_lt_card hl
  have he := Nat.le_of_lt_succ (mem_range.mp hb)
  have hu := (Nat.add_le_add_right he k).trans hc
  refine ⟨b,⟨hu,?_⟩,he⟩
  intro j hj hk
  have hj' := hk.trans_le hu
  rw [Array.getElem?_eq_getElem hj']
  cases eq : u[j] with
  | false => rfl
  | true =>
    have ht : u[j]? = some true := by rw [Array.getElem?_eq_getElem hj',eq]
    obtain ⟨i,t,hs,hx,hy⟩ := (h.busy j).mp ht
    apply False.elim
    apply hfree
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (slot_bound hs),?_⟩
    have hp : (lo t).val < (hi t).val ∧ 0 < k := by omega
    simp only [bad,hs,blocked,ite_eq_left hp,mem_Ico]
    omega

theorem Ledger.reads_le (h : Ledger u (slot a) lo hi) (k : Word D) (hu : u.size < 2^D) :
    (search u k).reads ≤ min u.size (barrier a lo hi k.val + k.val) := by
  have hs := search_spec u k hu
  have hb := hs.bound
  rw [zero_add] at hb
  refine le_min hb ?_
  by_cases hc : barrier a lo hi k.val + k.val ≤ u.size
  · obtain ⟨b,hb',hl⟩ := h.gap hc
    obtain ⟨ok,he⟩ := hs.least b hb'
    have hr := (hs.hit ok).2
    rw [zero_add] at hr
    exact hr.trans_le (Nat.add_le_add_right (he.trans hl) _)
  exact hb.trans (le_of_not_ge hc)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
