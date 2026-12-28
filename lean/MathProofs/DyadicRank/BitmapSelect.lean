import MathProofs.DyadicRank.BitmapProvision

/-! Look for the first empty record before touching the graph.
At the end of the table no record transfer is issued. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word narrow narrow_ok)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth advance advance_spec before before_spec)
variable {n D : ℕ}

structure Pick where
  ok : Bool
  index : ℕ
  cost : ℕ

def skipFee (n D : ℕ) := D+1 + transfer D (ticketBits n) + 1 + D

def lastFee (n D : ℕ) (ok : Bool) :=
  if ok then D+1 + transfer D (ticketBits n) + 1 else D+1

def inspectSlots (a : Heap n) (z : Word D) : ℕ → Word D → Pick
  | 0, i => ⟨false,i.val,0⟩
  | fuel+1, i =>
    let c := before i z
    if c.1 then
      let fee := c.2+1 + transfer D (ticketBits n) + 1
      if vacant a i.val then ⟨true,i.val,fee⟩
      else
        let j := advance D i.val 1
        let t := inspectSlots a z fuel j.1
        {t with cost := t.cost + (fee+j.2)}
    else ⟨false,i.val,c.2+1⟩

structure Choice (a : Heap n) (i : ℕ) (r : Pick) : Prop where
  lo : i ≤ r.index
  hit : r.ok = true → a.book[r.index]? = some none
  least : ∀ j, i ≤ j → a.book[j]? = some none → r.ok = true ∧ r.index ≤ j
  miss : r.ok = false → r.index = a.book.size

theorem inspectSlots_spec (a : Heap n) (z : Word D) (hz : z.val = a.book.size)
    (fuel : ℕ) (i : Word D) (hi : i.val ≤ z.val) (hf : z.val-i.val < fuel) :
    let r := inspectSlots a z fuel i
    Choice a i.val r ∧ r.cost = (r.index-i.val)*skipFee n D + lastFee n D r.ok := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    simp only [inspectSlots,before_spec,decide_eq_true_eq]
    by_cases h : i.val < z.val
    · rw [ite_eq_left h]
      by_cases hv : vacant a i.val = true
      · rw [ite_eq_left hv]
        refine ⟨⟨le_rfl,fun _ => (vacant_iff _ _).mp hv,fun _ hj _ => ⟨rfl,hj⟩,by simp⟩,?_⟩
        simp [lastFee]
      · rw [ite_eq_right hv]
        obtain ⟨he,hj⟩ := advance_spec (L := D) (x := i.val) (y := 1)
          ((Nat.succ_le_of_lt h).trans_lt z.isLt)
        have hc : (advance D i.val 1).2 = D := congrArg Prod.snd he
        let r := inspectSlots a z f (advance D i.val 1).1
        obtain ⟨ht,hu⟩ := ih (advance D i.val 1).1 (by omega) (by omega)
        have hl : i.val+1 ≤ r.index := hj.symm.trans_le ht.lo
        refine ⟨⟨le_trans (Nat.le_succ _) hl,ht.hit,?_,ht.miss⟩,?_⟩
        · intro j hij hs
          have hn : j ≠ i.val := fun e => hv ((vacant_iff _ _).mpr (e ▸ hs))
          exact ht.least j (by omega) hs
        · have hn : r.index-i.val = r.index-(advance D i.val 1).1.val+1 := by omega
          change r.cost + _ = (r.index-i.val)*skipFee n D + lastFee n D r.ok
          rw [hn,Nat.succ_mul,hc]
          change r.cost + skipFee n D = _
          change r.cost = _ at hu
          rw [hu]
          exact Nat.add_right_comm _ _ _
    · rw [ite_eq_right h]
      refine ⟨⟨le_rfl,by simp,?_,fun _ => (le_antisymm hi (le_of_not_gt h)).trans hz⟩,?_⟩
      · intro j hj hs
        have := vacancy_bound hs
        omega
      · simp [lastFee]

def selectSlot (a : Heap n) :=
  let d := cursorWidth a.book.size
  let r := inspectSlots a (narrow d a.book.size) (a.book.size+1) (narrow d 0)
  {r with cost := transfer d d + d + r.cost + 1}

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
