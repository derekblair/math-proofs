import MathProofs.DyadicRank.StoredWalkIngest
import MathProofs.DyadicRank.StoredBitSlab

/-! A packed occurrence bank. The first n words are heads. Node t+1
has target and predecessor at n+2t and n+2t+1. A zero link ends
the row. Each step in a chain reduces the bound on the next link. -/
noncomputable section
namespace DyadicRank.StoredWalk.Bucket
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream (get set set_spec)
open File (Heads Item)
variable {n w t i : ℕ} {b c : Bank}

def base (n t : ℕ) := n + 2*t

def chain (w : ℕ) (b : Bank) : ℕ → ℕ → List (Fin n) → Prop
  | _, i, [] => i = 0
  | t, i, y :: ys =>
    0 < i ∧ i ≤ t ∧ get w b (base n (i-1)) = y.val ∧
      chain w b (i-1) (get w b (base n (i-1)+1)) ys

def models (w : ℕ) (b : Bank) (t : ℕ) (v : Heads n) :=
  ∀ x : Fin n, chain w b t (get w b x.val) v[x.val]

theorem chain.keep {ys : List (Fin n)} (h : chain w b t i ys)
    (he : ∀ j, n ≤ j → j < base n t → get w c j = get w b j) :
    chain w c t i ys := by
  induction ys generalizing t i with
  | nil => exact h
  | cons y ys ih =>
    obtain ⟨hi, ht, hy, hl⟩ := h
    rw [chain, he (base n (i-1)) (by unfold base; omega) (by unfold base; omega),
      he (base n (i-1)+1) (by unfold base; omega) (by unfold base; omega)]
    exact ⟨hi, ht, hy, ih hl (fun j hj hk => he j hj (by unfold base at *; omega))⟩

theorem chain.succ {ys : List (Fin n)} (h : chain w b t i ys) :
    chain w b (t+1) i ys := by
  cases ys with
  | nil => exact h
  | cons y ys => exact ⟨h.1, Nat.le_succ_of_le h.2.1, h.2.2⟩

def insert (n w : ℕ) (b : Bank) (t x y : ℕ) :=
  let j := base n t
  let a := set w b j y
  let d := set w a (j+1) (get w b x)
  set w d x (t+1)

theorem insert_spec {v : Heads n} (h : models w b t v) (a : Item n) (hx : a.1.val < n)
    (hn : n ≤ 2^w) (ht : t+1 < 2^w) (hb : base n (t+1) * w ≤ b.size) :
    let c := insert n w b t a.1.val a.2.val
    c.size = b.size ∧ models w c (t+1) (File.put v a.1.val a.2.val) := by
  have hk : get w b a.1.val < 2^w := Fin.isLt _
  obtain ⟨hs, hy, ho⟩ := set_spec
    ((Nat.mul_le_mul_right w (show base n t + 1 ≤ base n (t+1) by unfold base; omega)).trans hb)
    (a.2.isLt.trans_le hn)
  obtain ⟨hs', hl, ho'⟩ := set_spec
    (((Nat.mul_le_mul_right w (show base n t + 1 + 1 ≤ base n (t+1) by unfold base; omega)).trans hb).trans_eq
      hs.symm) hk
  obtain ⟨hs'', hh, ho''⟩ := set_spec
    (((Nat.mul_le_mul_right w (show a.1.val + 1 ≤ base n (t+1) by unfold base; omega)).trans hb).trans_eq
      (hs'.trans hs).symm) ht
  let c := insert n w b t a.1.val a.2.val
  have keep (x : Fin n) : chain w c t (get w b x.val) v[x.val] := by
    refine (h x).keep (fun j hj hj' => ?_)
    exact (ho'' j (by omega)).trans ((ho' j (by omega)).trans (ho j hj'.ne))
  refine ⟨hs''.trans (hs'.trans hs), fun x => ?_⟩
  rw [File.put_read]
  split
  · rename_i e
    have head : get w c x.val = t+1 := (congrArg (get w c) e.symm).trans hh
    have target : get w c (base n t) = a.2.val :=
      (ho'' _ (by unfold base; omega)).trans ((ho' _ (by omega)).trans hy)
    have link : get w c (base n t+1) = get w b x.val :=
      (ho'' _ (by unfold base; omega)).trans (hl.trans (congrArg (get w b) e))
    change chain w c (t+1) (get w c x.val) (a.2 :: v[x.val])
    rw [head, chain, Nat.add_sub_cancel, target, link]
    exact ⟨by omega, le_rfl, rfl, keep x⟩
  · rename_i e
    have head : get w c x.val = get w b x.val :=
      (ho'' _ (Ne.symm e)).trans ((ho' _ (by unfold base; omega)).trans
        (ho _ (by unfold base; omega)))
    change chain w c (t+1) (get w c x.val) v[x.val]
    rw [head]
    exact (keep x).succ

end DyadicRank.StoredWalk.Bucket
