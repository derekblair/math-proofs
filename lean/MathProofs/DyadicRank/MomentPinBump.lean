import MathProofs.DyadicRank.MomentPinCount

/-! Increment the incoming histogram in one deduplicated row.
Reserve a key read, a counter read and write and the adder columns. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
variable {n : ℕ}

def pinArcFee (n : ℕ) :=
  let d := cursorWidth n
  3*transfer d d + 2*d + 1

def bumpPins (a : Fin n → ℕ) : List (Fin n) → (Fin n → ℕ) × ℕ
  | [] => (a,0)
  | x::xs =>
    let t := bumpPins a xs
    let d := cursorWidth n
    let q := advance d (t.1 x) 1
    (Function.update t.1 x q.1.val,t.2+(3*transfer d d+(d+q.2)+1))

theorem bumpPins_spec (a : Fin n → ℕ) (ha : ∀ y, a y < n)
    {xs : List (Fin n)} (hx : xs.Nodup) :
    (∀ y, (bumpPins a xs).1 y = a y + if y ∈ xs then 1 else 0) ∧
    (bumpPins a xs).2 = xs.length*pinArcFee n := by
  induction xs with
  | nil => simp [bumpPins]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    obtain ⟨he,hf⟩ := ih ht
    have hu : (bumpPins a xs).1 x = a x := by rw [he,ite_eq_right hn,Nat.add_zero]
    have hb : n+1 ≤ 2^cursorWidth n := Nat.le_pow_clog (by decide : 1 < 2) (n+1)
    have hs : (bumpPins a xs).1 x+1 < 2^cursorWidth n :=
      (Nat.succ_lt_succ (hu.trans_lt (ha x))).trans_le hb
    have hv := advance_spec hs
    constructor
    · intro y
      rw [bumpPins]
      by_cases hy : y = x
      · subst y
        simp only [Function.update_self,hv.2,List.mem_cons_self,ite_true]
        exact congrArg (· + 1) hu
      · simp only [Function.update_of_ne hy,he,List.mem_cons,hy,false_or]
    · simp only [bumpPins,hf,hv.1,List.length_cons,Nat.succ_mul,pinArcFee,two_mul]

end DyadicRank.Cache.Slots.Deferred.Direct
