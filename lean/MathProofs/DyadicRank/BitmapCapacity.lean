import MathProofs.DyadicRank.BitmapGaps

/-! At most m-1 intervals can obstruct a request when a slot is
vacant. Reserve space for those intervals, their preceding gaps
and the new request. No multiplication is done in a narrow word. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word)
open Finset
variable {n D i k L : ℕ} {a : Heap n} {u : Array Bool}
variable {lo hi : Ticket n → Word D}

def capacity (m L : ℕ) := m*L + (m-1)*(L-1)

theorem capacity_succ (m L : ℕ) : capacity (m+1) L = m*(L+(L-1))+L := by
  rw [capacity,Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_add]
  omega

theorem vacancy_bound (h : a.book[i]? = some none) : i < a.book.size := by
  by_contra hn
  rw [Array.getElem?_eq_none (le_of_not_gt hn)] at h
  contradiction

theorem barrier_le (h : a.book[i]? = some none) (hk : k ≤ L)
    (hl : ∀ j t, slot a j = some t → (hi t).val ≤ (lo t).val+L) :
    barrier a lo hi k + k ≤ capacity a.book.size L := by
  have hi' := vacancy_bound h
  have hm := mem_range.mpr hi'
  have hs : slot a i = none := by simp [slot,h]
  let f := fun j => loss lo hi k (slot a j)
  have hu : ∀ j, f j ≤ L+(L-1) := by
    intro j
    unfold f
    cases he : slot a j with
    | none => exact Nat.zero_le _
    | some t =>
      have hb := hl j t he
      rw [loss]
      split <;> omega
  have hz : f i = 0 := by simp only [f,hs,loss]
  have hb : barrier a lo hi k ≤ (a.book.size-1)*(L+(L-1)) := by
    calc
      _ = ∑ j ∈ (range a.book.size).erase i, f j := by
        have he := sum_erase_add (range a.book.size) f hm
        rw [hz,add_zero] at he
        exact he.symm
      _ ≤ ∑ _j ∈ (range a.book.size).erase i, (L+(L-1)) := sum_le_sum fun j _ => hu j
      _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hm,card_range]
  have hc := capacity_succ (a.book.size-1) L
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a.book.size)] at hc
  rw [hc]
  exact Nat.add_le_add hb hk

theorem Ledger.space (hu : Ledger u (slot a) lo hi) (h : a.book[i]? = some none)
    (hk : k ≤ L) (hl : ∀ j t, slot a j = some t → (hi t).val ≤ (lo t).val+L)
    (hc : capacity a.book.size L ≤ u.size) : ∃ b, Hole u k b := by
  obtain ⟨b,hb,_⟩ := hu.gap ((barrier_le h hk hl).trans hc)
  exact ⟨b,hb⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
