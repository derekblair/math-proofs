import MathProofs.DyadicRank.FlatSpoolRun
import MathProofs.DyadicRank.FlatInPlaceMeter

/-! Check the proposed end before the first tape write.
Acceptance reuses both scans. A refused put returns the input undisturbed
and charges the two scans and reservation columns. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word narrow)
open Slab (Bank)
open Online (State)
variable {v : State} {t : Demand} {A B : ℕ}

def preflight (A : ℕ) (v : Deck) : Op → (Bool × Deck) × ℕ
  | .put w x =>
    let i := vacancy v.bits v.tape v.slots 0
    let z := total v.bits v.tape v.slots
    let j := max v.slots (i.1+1)
    let d := max v.bits (z.1+w)
    let test := reserve A 0 j d
    if test.1 ≠ none then
      let u := commitWord v.slots v.bits j d z.1 v.tape x
      ((true,⟨j,d,u.1.2⟩),i.2+z.2+u.2+test.2)
    else ((false,v),i.2+z.2+test.2)
  | .drop i =>
    let r := action v (.drop i)
    ((true,r.1.2),r.2)

def scans (v : Deck) :=
  (vacancy v.bits v.tape v.slots 0).2 + (total v.bits v.tape v.slots).2

theorem preflight_eq (h : Valid v t) (hb : v.data.size ≤ B) (ha : B+1 = 2^A) (op : Op) :
    let a := view v
    let r := action a op
    let fee := (guarded A v op).2
    preflight A a op = if span (edit v op).1.2 ≤ B then
      ((true,r.1.2),r.2+fee) else ((false,a),scans a+fee) := by
  cases op with
  | drop i =>
    obtain ⟨_,g,_⟩ := h
    have hz : span (edit v (.drop i)).1.2 ≤ B := g.space.trans hb
    simp only [preflight,ite_eq_left hz,guarded,Nat.add_zero]
  | put w x =>
    have he (j d : ℕ) : (reserve A 0 j d).1 ≠ none ↔ stop 0 j d ≤ B := by
      rw [reserve_eq,← ha]
      unfold stop base
      by_cases hs : 0+j*Cache.Slots.Deferred.cursorWidth d+d < B+1
      · rw [ite_eq_left hs]
        exact iff_of_true (fun e => by cases e) (Nat.le_of_lt_succ hs)
      · rw [ite_eq_right hs]
        exact iff_of_false (fun h' => h' rfl) (fun h' => hs (Nat.lt_succ_of_le h'))
    have hi := (vacancy_spec v.bits v.data v.slots 0).1
    have hl := (total_spec v.bits v.data v.slots).1
    simp only [preflight,action,view,scans,guarded,span,edit,issue,write,survey,hi,hl,he]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
