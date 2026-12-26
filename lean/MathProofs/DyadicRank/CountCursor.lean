import MathProofs.DyadicRank.DeferredSpace

/-! Sequential placement of the counts. The carry of i + complement(m) + 1
stops the copy at m. Fuel makes the loop total even on malformed lengths.
Array capacity and the address of the next push are handled by the caller. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred
open Arena
variable {L k : ℕ}

def advance (L x y : ℕ) :=
  let a := Bits.adc L x y 0
  (narrow L a.1,a.2)

theorem advance_spec {x y : ℕ} (h : x+y < 2^L) :
    advance L x y = (narrow L (x+y),L) ∧ (advance L x y).1.val = x+y := by
  rw [advance,Bits.adc_spec L x y 0 (by omega) (by omega) (by decide)]
  exact ⟨rfl,narrow_ok _ _ h⟩

def before (i m : Word L) :=
  let t := Bits.adc L i.val (2^L-1-m.val) 1
  (decide (t.1 < 2^L),t.2)

theorem before_spec (i m : Word L) :
    before i m = (decide (i.val < m.val),L) := by
  have hm := m.isLt
  rw [before,Bits.adc_spec L i.val (2^L-1-m.val) 1 i.isLt (by omega) (by decide)]
  exact Prod.ext (decide_eq_decide.mpr (by omega)) rfl

def copyRate (α L k : ℕ) := transfer α k + transfer L k + 3*L + 1

/-- The index and the destination cursor both advance in L columns.
The destination cursor is returned for use as the next base. -/
structure Tape (k L : ℕ) where
  data : Array (Word k)
  pos : Word L
  cost : ℕ

def copyLoop (α : ℕ) (src : Array (Word k)) (m : Word L) :
    ℕ → Word L → Tape k L → Tape k L
  | 0, _, t => t
  | fuel+1, i, t =>
    let c := before i m
    if c.1 then
      let a := advance L i.val 1
      let b := advance L t.pos.val 1
      let x := src[i.val]?.getD (narrow k 0)
      copyLoop α src m fuel a.1
        ⟨t.data.push x,b.1,t.cost + (transfer α k + transfer L k + c.2 + a.2 + b.2 + 1)⟩
    else ⟨t.data,t.pos,t.cost + (c.2+1)⟩

theorem copyLoop_spec (α : ℕ) (src : Array (Word k)) (m : Word L) (hm : m.val = src.size)
    (fuel : ℕ) (i : Word L) (t : Tape k L) (hi : i.val ≤ src.size)
    (hf : src.size-i.val < fuel) (ht : t.pos.val+(src.size-i.val) < 2^L) :
    let u := copyLoop α src m fuel i t
    u.data.toList = t.data.toList ++ src.toList.drop i.val ∧
    u.pos.val = t.pos.val+(src.size-i.val) ∧
    u.cost = t.cost+(src.size-i.val)*copyRate α L k+(L+1) := by
  induction fuel generalizing i t with
  | zero => omega
  | succ fuel ih =>
    have hs : src.size < 2^L := by rw [← hm]; exact m.isLt
    simp only [copyLoop,before_spec,hm,decide_eq_true_eq]
    by_cases h : i.val < src.size
    · rw [ite_eq_left h]
      have ha := advance_spec (L := L) (x := i.val) (y := 1) (by omega)
      have hb := advance_spec (L := L) (x := t.pos.val) (y := 1) (by omega)
      have hlen : src.size-i.val = src.size-(i.val+1)+1 := by omega
      let v : Tape k L := ⟨t.data.push src[i.val],(advance L t.pos.val 1).1,
        t.cost + (transfer α k + transfer L k + L + (advance L i.val 1).2 +
          (advance L t.pos.val 1).2 + 1)⟩
      have hv : v.pos.val = t.pos.val+1 := hb.2
      obtain ⟨he,hp,hc⟩ := ih (advance L i.val 1).1 v
        (by rw [ha.2]; omega) (by rw [ha.2]; omega) (by rw [ha.2,hv]; omega)
      simp only [Array.getElem?_eq_getElem h,Option.getD_some]
      refine ⟨he.trans ?_,hp.trans ?_,hc.trans ?_⟩
      · have hi' : i.val < src.toList.length := by simpa using h
        rw [ha.2,List.drop_eq_getElem_cons hi']
        simp [v]
      · rw [ha.2,hv]
        omega
      · rw [ha.2,hlen]
        simp only [v,ha.1,hb.1,copyRate]
        ring
    · have he : src.toList.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using (le_of_not_gt h))
      rw [ite_eq_right h,he,show i.val = src.size by omega]
      simp

def copyArray (α : ℕ) (src : Array (Word k)) (t : Tape k L) :=
  copyLoop α src (narrow L src.size) (src.size+1) (narrow L 0) t

theorem copyArray_spec (α : ℕ) (src : Array (Word k)) (t : Tape k L)
    (ht : t.pos.val+src.size < 2^L) :
    let u := copyArray α src t
    u.data.toList = t.data.toList ++ src.toList ∧
    u.pos.val = t.pos.val+src.size ∧
    u.cost = t.cost+src.size*copyRate α L k+(L+1) := by
  have hz := narrow_ok L 0 (by positivity)
  have he := copyLoop_spec α src (narrow L src.size) (narrow_ok _ _ (by omega))
    (src.size+1) (narrow L 0) t (by rw [hz]; omega) (by omega) (by rw [hz]; omega)
  simpa only [copyArray,hz,List.drop_zero,Nat.sub_zero] using he

end DyadicRank.Cache.Slots.Deferred
