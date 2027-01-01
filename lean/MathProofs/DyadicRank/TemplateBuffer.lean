import MathProofs.DyadicRank.WalkSelect
import MathProofs.DyadicRank.CountCursor

/-! Store one array per bucket, with the last discovered image first.
An adder compares the read cursor to the exclusive end before every
read. Advancing, testing and accounting use a tail-recursive loop. -/
namespace DyadicRank.Sieve.Pinned.Discovery.Template
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec before before_spec cursorWidth)
variable {n L : ℕ} {S : Type}

abbrev Parcel (n : ℕ) := Key n × Array (Fin n)

def reversePush : List (Fin n) → Array (Fin n)
  | [] => #[]
  | a::xs => (reversePush xs).push a

theorem reversePush_list (xs : List (Fin n)) :
    (reversePush xs).toList = xs.reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [reversePush,ih]

theorem reversePush_size (xs : List (Fin n)) : (reversePush xs).size = xs.length := by
  simpa using congrArg List.length (reversePush_list xs)

def turn (j : Job n) : Parcel n := (j.1,reversePush j.2)

/-- The logical image transfer already pays one unit. Add address
and data fields, comparison, advance and one branch per success. -/
def readRate (L : ℕ) := 4*L+1
def scanCost (L d : ℕ) := d*readRate L + (L+1)
def width (src : Array (Fin n)) := cursorWidth (max n src.size)

theorem width_spec (src : Array (Fin n)) :
    n < 2^width src ∧ src.size < 2^width src := by
  have h : max n src.size < 2^width src :=
    Nat.le_pow_clog (by decide : 1 < 2) (max n src.size+1)
  exact ⟨(le_max_left _ _).trans_lt h,(le_max_right _ _).trans_lt h⟩

def imageWalk (step : S → Fin n → S) (src : Array (Fin n)) (d : Word L) :
    ℕ → Word L → S → ℕ → S × ℕ
  | 0, _, v, c => (v,c)
  | fuel+1, i, v, c =>
    let test := before i d
    if test.1 then
      match src[i.val]? with
      | none => (v,c+test.2+1)
      | some a =>
        let u := advance L i.val 1
        imageWalk step src d fuel u.1 (step v a) (c+(test.2+u.2+2*L+1))
    else (v,c+(test.2+1))

theorem imageWalk_spec (step : S → Fin n → S) (src : Array (Fin n))
    (d : Word L) (hd : d.val = src.size) (fuel : ℕ) (i : Word L) (v : S) (c : ℕ)
    (hi : i.val ≤ src.size) (hf : src.size-i.val < fuel) :
    imageWalk step src d fuel i v c =
      ((src.toList.drop i.val).foldl step v,c+scanCost L (src.size-i.val)) := by
  induction fuel generalizing i v c with
  | zero => omega
  | succ fuel ih =>
    simp only [imageWalk,before_spec,hd,decide_eq_true_eq]
    by_cases h : i.val < src.size
    · have hfit : i.val+1 < 2^L := by
        have := d.isLt
        omega
      have ha := advance_spec (L := L) (x := i.val) (y := 1) hfit
      have he := ih (advance L i.val 1).1 (step v src[i.val])
        (c+(L+(advance L i.val 1).2+2*L+1)) (by rw [ha.2]; omega) (by rw [ha.2]; omega)
      have hi' : i.val < src.toList.length := by simpa using h
      rw [ite_eq_left h,Array.getElem?_eq_getElem h]
      refine he.trans ?_
      rw [ha.2,List.drop_eq_getElem_cons hi',List.foldl_cons]
      have hl : src.size-i.val = src.size-(i.val+1)+1 := by omega
      refine Prod.ext ?_ ?_
      · simp
      · simp only [ha.1,hl,scanCost,Nat.succ_mul (src.size-(i.val+1)) (readRate L)]
        unfold readRate
        omega
    · have ht : src.toList.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using le_of_not_gt h)
      rw [ite_eq_right h,ht,show i.val = src.size by omega]
      simp [scanCost]

def readImages (step : S → Fin n → S) (src : Array (Fin n)) (v : S) :=
  let L := width src
  imageWalk step src (narrow L src.size) (src.size+1) (narrow L 0) v 0

theorem readImages_spec (step : S → Fin n → S) (src : Array (Fin n)) (v : S) :
    readImages step src v = (src.toList.foldl step v,scanCost (width src) src.size) := by
  let L := width src
  have hz := narrow_ok L 0 (by positivity)
  have h := imageWalk_spec step src (narrow L src.size) (narrow_ok _ _ (width_spec src).2)
    (src.size+1) (narrow L 0) v 0 (by rw [hz]; omega) (by omega)
  simpa only [readImages,hz,List.drop_zero,Nat.sub_zero,zero_add] using h

end DyadicRank.Sieve.Pinned.Discovery.Template
