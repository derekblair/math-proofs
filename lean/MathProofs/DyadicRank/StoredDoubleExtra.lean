import MathProofs.DyadicRank.StoredDoubleOld

/-! The extra half has one nonempty row. Emit its payload with
the existing consecutive-name writer. No input row is read. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Emit (Produced Sent serial)
open Label (source)
open StoredPad (old extra hostList)

def fan (w dst m : ℕ) (b : Bank) : Sent :=
  let u := Label.numbers w m 0 dst b
  ⟨m,u.1,u.2⟩

def back (w n a : ℕ) : ℕ → ℕ → ℕ → Bank → Sent
  | 0, _, _, b => ⟨0,b,0⟩
  | k+1, i, dst, b =>
    let m := if i = a then n else 0
    let u := word w dst m b
    let v := fan w (dst+w) m u.bank
    Emit.combine u (Emit.combine v (back w n a k (i+1) (dst+w+w*m) v.bank))

variable {n w dst m i : ℕ} {G : Route.Input n} {a : Fin n} {vs : List (Fin n)} {b : Bank}

theorem fan_spec (hw : m ≤ 2^w) (hr : dst+w*m ≤ b.size) :
    Produced dst w b 0 (List.range m) (fan w dst m b) := by
  obtain ⟨hu,hv,hc⟩ := Label.numbers_spec (i := 0) (by simpa using hw) hr
  rw [← List.range_eq_range'] at hv
  exact ⟨(List.length_range).symm,hv,by rw [List.length_range]; exact hu,
    by rw [List.length_range,zero_add]; exact hc⟩

def second (G : Route.Input n) (a : Fin n) (vs : List (Fin n)) :=
  serial (source (hostList G a)) (pos (vs.map extra))

theorem second_cons (G : Route.Input n) (a x : Fin n) (vs : List (Fin n)) :
    let m := if x.val = a.val then n else 0
    second G a (x :: vs) = [m] ++ (List.range m ++ second G a vs) := by
  change serial _ ((extra x).val :: pos (vs.map extra)) = _
  rw [serial,source,dite_eq_left (extra x).isLt,StoredPad.extra_row]
  by_cases h : x = a
  · subst x
    simp only [ite_true,old_pos,pos_finRange,List.length_range]
    rfl
  · simp only [ite_eq_right h,ite_eq_right (mt Fin.ext h)]
    rfl

theorem back_spec (hi : pos vs = List.range' i vs.length) (hw : n < 2^w)
    (hr : dst+w*(second G a vs).length ≤ b.size) :
    Produced dst w b 0 (second G a vs) (back w n a.val vs.length i dst b) := by
  induction vs generalizing i dst b with
  | nil => exact Emit.empty ..
  | cons x vs ih =>
    rw [List.length_cons,List.range'_succ] at hi
    obtain ⟨rfl,hi'⟩ := List.cons.inj (show x.val :: pos vs = i :: _ from hi)
    let m := if x.val = a.val then n else 0
    have hm : m < 2^w := by unfold m; split <;> omega
    rw [second_cons] at hr
    change dst+w*([m] ++ (List.range m ++ second G a vs)).length ≤ b.size at hr
    simp only [List.length_append,List.length_singleton,List.length_range,Nat.mul_add,Nat.mul_one] at hr
    have hu := word_spec (dst := dst) (b := b) hm (by omega)
    have hv := fan_spec (dst := dst+w) (b := (word w dst m b).bank) hm.le
      (by rw [hu.window.size]; omega)
    have hz := ih hi' (dst := dst+w+w*m) (b := (fan w (dst+w) m (word w dst m b).bank).bank)
      (by rw [hv.window.size,hu.window.size]; omega)
    rw [second_cons,List.length_cons,back]
    exact prepend hu (hv.join hz)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Double
