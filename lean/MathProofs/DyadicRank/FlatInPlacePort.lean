import MathProofs.DyadicRank.FlatInPlaceCapacity

/-! Replace the comparison with the carry-producing reservation
circuit. Count its columns on each put, including a rejected put. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window load store)
open Online (State)
variable {v : State} {t : Demand} {A : ℕ}

def guarded (A : ℕ) (v : State) : Op → ((Bool × State) × ℕ) × ℕ
  | .put w x =>
    let p := survey v w
    let test := reserve A 0 p.slots p.bits
    let r :=
      if 0 < w ∧ test.1 ≠ none then
        let u := issue v p x
        ((true,u.1.2),u.2.1)
      else ((false,v),p.probes)
    (r,test.2)
  | .drop i => (attempt v (.drop i),0)

theorem guarded_eq (hb : v.data.size+1 = 2^A) (op : Op) :
    (guarded A v op).1 = attempt v op := by
  cases op with
  | drop => rfl
  | put w x =>
    have he (s d : ℕ) : (reserve A 0 s d).1 ≠ none ↔ stop 0 s d ≤ v.data.size := by
      rw [reserve_eq,← hb]
      unfold stop base
      by_cases hs : 0+s*cursorWidth d+d < v.data.size+1
      · rw [ite_eq_left hs]
        exact iff_of_true (fun e => by cases e) (Nat.le_of_lt_succ hs)
      · rw [ite_eq_right hs]
        exact iff_of_false (fun h => h rfl) (fun h => hs (Nat.lt_succ_of_le h))
    simp only [guarded,he,attempt]

theorem guarded_columns (h : Valid v t) (op : Op) (A M : ℕ) (hm : v.slots+1 ≤ M) :
    (guarded A v op).2 ≤ reserveFee A 0 M 0 := by
  cases op with
  | drop => exact Nat.zero_le _
  | put w x =>
    obtain ⟨m,c,b⟩ := v
    obtain ⟨a,f,g⟩ := h
    have hl : max m (t.gap+1) ≤ M :=
      max_le ((Nat.le_succ m).trans hm) ((Nat.succ_le_succ g.gap.le).trans
        ((Nat.succ_le_succ (gap_spec a).1).trans hm))
    have he : cursorWidth (max m (t.gap+1)) ≤ cursorWidth M :=
      Nat.clog_mono_right 2 (Nat.succ_le_succ hl)
    simp only [guarded,survey_eq f g,reserve_eq]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ he) A) A

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace
