import MathProofs.DyadicRank.PackedLayout
import MathProofs.DyadicRank.PrimeTape

/-! Read a half-open interval in descending order, starting anew at
the exclusive end for every use. The lower bound may be nonzero.
The extra test at equality never issues a read. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Packed
open Arena (Word narrow narrow_ok)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (Segment segments cursorWidth before before_spec)
open Radix.PrimeTape (retreat retreat_succ)
variable {n D : ℕ} {S : Type}

def reverseRate (n D : ℕ) := 2*D + transfer D (cursorWidth n) + 2
def rangeFee (n D d : ℕ) := d*reverseRate n D + (D+1)

def descend (step : S → Fin n → S) (src : Array (Fin n)) (lo : Word D) :
    ℕ → Word D → S → ℕ → S × ℕ
  | 0, _, w, c => (w,c)
  | fuel+1, i, w, c =>
    let t := before lo i
    if t.1 then
      let r := retreat i
      match r.1 with
      | none => (w,c+t.2+r.2+2)
      | some j =>
        let bill := c+(t.2+r.2+transfer D (cursorWidth n)+2)
        match src[j.val]? with
        | none => (w,bill)
        | some x => descend step src lo fuel j (step w x) bill
    else (w,c+(t.2+1))

theorem descend_spec (step : S → Fin n → S) (src : Array (Fin n)) (lo : Word D)
    (xs : List (Fin n)) (hs : Segment D src lo.val xs.reverse)
    (fuel : ℕ) (i : Word D) (w : S) (c : ℕ)
    (hi : i.val = lo.val+xs.length) (hf : xs.length < fuel) :
    descend step src lo fuel i w c = (xs.foldl step w,c+rangeFee n D xs.length) := by
  induction xs generalizing fuel i w c with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [List.length_nil,add_zero] at hi
      simp [descend,before_spec,hi,rangeFee]
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [List.reverse_cons] at hs
      obtain ⟨ht,hx⟩ := segments hs
      rw [List.length_reverse] at hx
      rw [List.length_cons,← Nat.add_assoc] at hi
      have hpos : lo.val < i.val := by omega
      have hr := retreat_succ i (lo.val+xs.length) hi
      have hj := narrow_ok D (lo.val+xs.length) (by have := i.isLt; omega)
      have he : src[lo.val+xs.length]? = some x := hx.2 0 (by simp)
      have h := ih ht fuel (narrow D (lo.val+xs.length)) (step w x)
        (c+(D+D+transfer D (cursorWidth n)+2)) hj (Nat.lt_of_succ_lt_succ hf)
      simp only [descend,before_spec,decide_eq_true_eq,ite_eq_left hpos,hr,hj,he]
      refine h.trans ?_
      rw [List.foldl_cons,List.length_cons,rangeFee,rangeFee,
        Nat.succ_mul xs.length (reverseRate n D)]
      unfold reverseRate
      exact Prod.ext rfl (by omega)

def readBack (step : S → Fin n → S) (src : Array (Fin n)) (lo hi : Word D) (w : S) :=
  descend step src lo (hi.val+1) hi w 0

theorem readBack_spec (step : S → Fin n → S) {src : Array (Fin n)} {lo hi : Word D}
    {xs : List (Fin n)} (hs : Segment D src lo.val xs)
    (he : hi.val = lo.val+xs.length) (w : S) :
    readBack step src lo hi w = (xs.reverse.foldl step w,rangeFee n D xs.length) := by
  have h := descend_spec step src lo xs.reverse (by rwa [List.reverse_reverse])
    (hi.val+1) hi w 0 (by rwa [List.length_reverse]) (by rw [List.length_reverse]; omega)
  simpa only [readBack,List.length_reverse,zero_add] using h

end DyadicRank.Sieve.Pinned.Discovery.Packed
