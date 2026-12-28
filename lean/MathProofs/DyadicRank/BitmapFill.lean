import MathProofs.DyadicRank.CountCursor

/-! Initialize any constant array through a bounded cursor. Charge
the size read, address initialization, comparisons, branches,
transfers and increments, including the exit at zero capacity. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (Word narrow narrow_ok)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (advance advance_spec before before_spec)
variable {α : Type} {D : ℕ}

def fillRate (D B : ℕ) := D+1 + transfer D B + D

def fillFee (D B m : ℕ) := transfer D D + D + (m*fillRate D B + (D+1))

def fillLoop (x : α) (B : ℕ) (z : Word D) : ℕ → Word D → Array α → Array α × ℕ
  | 0, _, a => (a,0)
  | fuel+1, i, a =>
    let c := before i z
    if c.1 then
      let j := advance D i.val 1
      let t := fillLoop x B z fuel j.1 (a.push x)
      (t.1,t.2 + (c.2+1 + transfer D B + j.2))
    else (a,c.2+1)

private theorem fillLoop_spec (x : α) (B : ℕ) (z : Word D) (fuel : ℕ)
    (i : Word D) (a : Array α) (hf : z.val-i.val < fuel) :
    let t := fillLoop x B z fuel i a
    t.1.toList = a.toList ++ List.replicate (z.val-i.val) x ∧
      t.2 = (z.val-i.val)*fillRate D B + (D+1) := by
  induction fuel generalizing i a with
  | zero => omega
  | succ f ih =>
    simp only [fillLoop,before_spec,decide_eq_true_eq]
    by_cases h : i.val < z.val
    · simp only [ite_eq_left h]
      obtain ⟨he,hj⟩ := advance_spec (L := D) (x := i.val) (y := 1)
        ((Nat.succ_le_of_lt h).trans_lt z.isLt)
      have hc : (advance D i.val 1).2 = D := congrArg Prod.snd he
      have hn : z.val-i.val = z.val-(advance D i.val 1).1.val+1 := by omega
      obtain ⟨ha,hb⟩ := ih (advance D i.val 1).1 (a.push x) (by omega)
      simp only [ha,hb,hc,hn]
      constructor
      · simp [List.replicate_succ]
      · rw [Nat.succ_mul,fillRate]
        omega
    · rw [ite_eq_right h]
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]

def fill (x : α) (D B m : ℕ) :=
  let t := fillLoop x B (narrow D m) (m+1) (narrow D 0) (Array.emptyWithCapacity m)
  (t.1,transfer D D + D + t.2)

theorem fill_eq (x : α) (D B m : ℕ) (hm : m < 2^D) :
    fill x D B m = (Array.replicate m x,fillFee D B m) := by
  have hz : (narrow D 0).val = 0 := narrow_ok _ _ (by positivity)
  have hu := narrow_ok D m hm
  obtain ⟨ha,hb⟩ := fillLoop_spec x B (narrow D m) (m+1) (narrow D 0)
    (Array.emptyWithCapacity m) (by rw [hu,hz]; omega)
  rw [hu,hz,Nat.sub_zero] at ha hb
  apply Prod.ext
  · have he : (fill x D B m).1.toList = (Array.replicate m x).toList := by
      simpa [fill] using ha
    exact congrArg List.toArray he
  · exact congrArg (transfer D D + D + ·) hb

theorem fillFee_eq (D B m : ℕ) : fillFee D B m = m*(3*D+B+2)+(4*D+2) := by
  unfold fillFee fillRate transfer
  ring

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
