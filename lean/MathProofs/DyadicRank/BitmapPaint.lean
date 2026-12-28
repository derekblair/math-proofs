import MathProofs.DyadicRank.BitmapSearch

/-! Set or clear a half-open run. Both operations use the same
forward cursor. Each step pays for its test, transfer and increment. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (advance advance_spec before before_spec)
variable {D : ℕ}

def paint (v : Bool) (z : Word D) : ℕ → Word D → Array Bool → Array Bool × ℕ
  | 0, _, a => (a,0)
  | fuel+1, i, a =>
    let c := before i z
    if c.1 then
      let j := advance D i.val 1
      let t := paint v z fuel j.1 (a.setIfInBounds i.val v)
      (t.1,t.2 + (c.2+1 + transfer D 1 + j.2))
    else (a,c.2+1)

def mark (a : Array Bool) (b z : Word D) (v : Bool) :=
  paint v z (a.size+1) b a

def writeFee (D k : ℕ) := k*(3*D+3) + (D+1)

structure Changed (a u : Array Bool) (b z : ℕ) (v : Bool) : Prop where
  size : u.size = a.size
  inside : ∀ j, b ≤ j → j < z → u[j]? = some v
  outside : ∀ j, ¬ (b ≤ j ∧ j < z) → u[j]? = a[j]?

private theorem paint_spec (v : Bool) (z : Word D) (fuel : ℕ) (i : Word D) (a : Array Bool)
    (hz : z.val ≤ a.size) (hf : z.val-i.val < fuel) :
    let t := paint v z fuel i a
    Changed a t.1 i.val z.val v ∧ t.2 = writeFee D (z.val-i.val) := by
  induction fuel generalizing i a with
  | zero => omega
  | succ fuel ih =>
    simp only [paint,before_spec,decide_eq_true_eq]
    by_cases h : i.val < z.val
    · rw [ite_eq_left h]
      have hi := h.trans_le hz
      have hs : i.val+1 < 2^D := (Nat.succ_le_of_lt h).trans_lt z.isLt
      obtain ⟨he,hj⟩ := advance_spec hs
      have hc : (advance D i.val 1).2 = D := congrArg Prod.snd he
      obtain ⟨ht,hu⟩ := ih (advance D i.val 1).1 (a.setIfInBounds i.val v)
        (by rw [Array.size_setIfInBounds]; exact hz) (by omega)
      refine ⟨⟨ht.size.trans (by rw [Array.size_setIfInBounds]),?_,?_⟩,?_⟩
      · intro j hl hr
        by_cases e : j = i.val
        · subst j
          rw [ht.outside i.val (by omega)]
          simp [Array.getElem?_setIfInBounds,hi]
        exact ht.inside j (by omega) hr
      · intro j hj'
        rw [ht.outside j (by omega),Array.getElem?_setIfInBounds,ite_eq_left hi]
        split_ifs <;> first | rfl | omega
      · have hn : z.val-i.val = z.val-(advance D i.val 1).1.val+1 := by omega
        simp only [hu,hc,hn,writeFee,transfer]
        ring
    · rw [ite_eq_right h]
      refine ⟨⟨rfl,fun _ _ _ => by omega,fun _ _ => rfl⟩,?_⟩
      simp [writeFee,Nat.sub_eq_zero_of_le (le_of_not_gt h)]

theorem mark_spec (a : Array Bool) (b z : Word D) (v : Bool) (hz : z.val ≤ a.size) :
    Changed a (mark a b z v).1 b.val z.val v ∧
      (mark a b z v).2 = writeFee D (z.val-b.val) :=
  paint_spec v z (a.size+1) b a hz (by omega)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
