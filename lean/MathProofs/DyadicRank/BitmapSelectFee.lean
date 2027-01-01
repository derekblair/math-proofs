import MathProofs.DyadicRank.BitmapSelect

/-! The full-table path bounds the charge, including the final
branch that dispatches to the loader or returns failure. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Arena (narrow narrow_ok)
open Cache.Slots (transfer)
open Cache.Slots.Deferred (cursorWidth)
variable {n : ℕ} {a : Heap n}

def pickFee (n m i : ℕ) (ok : Bool) :=
  let d := cursorWidth m
  transfer d d + d + (i*skipFee n d + lastFee n d ok) + 1

def pickLimit (n m : ℕ) := pickFee n m m false

def Full (a : Heap n) := ∀ i : ℕ, a.book[i]? ≠ some none

theorem selectSlot_spec (a : Heap n) :
    Choice a 0 (selectSlot a) ∧
      (selectSlot a).cost = pickFee n a.book.size (selectSlot a).index (selectSlot a).ok := by
  let d := cursorWidth a.book.size
  let r := inspectSlots a (narrow d a.book.size) (a.book.size+1) (narrow d 0)
  have hz := narrow_ok d a.book.size (Packed.vertex_fit _)
  have hi := narrow_ok d 0 (by positivity)
  obtain ⟨h,hc⟩ := inspectSlots_spec a _ hz (a.book.size+1) (narrow d 0)
    (by rw [hi]; exact Nat.zero_le _) (by rw [hz,hi]; omega)
  rw [hi] at h hc
  rw [Nat.sub_zero] at hc
  refine ⟨⟨h.lo,h.hit,h.least,h.miss⟩,?_⟩
  change transfer d d + d + r.cost + 1 =
    transfer d d + d + (r.index*skipFee n d + lastFee n d r.ok) + 1
  exact congrArg (fun c => transfer d d + d + c + 1) hc

theorem selectSlot_full (a : Heap n) : (selectSlot a).ok = false ↔ Full a := by
  have h := (selectSlot_spec a).1
  constructor
  · intro hf i hi
    have he := (h.least i (Nat.zero_le _) hi).1
    rw [hf] at he
    contradiction
  · intro hf
    cases he : (selectSlot a).ok with
    | false => rfl
    | true => exact (hf _ (h.hit he)).elim

theorem full_fee (h : Full a) : (selectSlot a).cost = pickLimit n a.book.size := by
  have hf := (selectSlot_full a).mpr h
  obtain ⟨hs,hc⟩ := selectSlot_spec a
  rw [hc,hs.miss hf,hf,pickLimit]

theorem pickLimit_eq (n m : ℕ) :
    let d := cursorWidth m
    pickLimit n m = m*(3*d+ticketBits n+3) + (4*d+3) := by
  simp [pickLimit,pickFee,lastFee,skipFee,transfer]
  ring

theorem selectSlot_le (a : Heap n) : (selectSlot a).cost ≤ pickLimit n a.book.size := by
  obtain ⟨hs,hc⟩ := selectSlot_spec a
  cases he : (selectSlot a).ok with
  | false => exact (full_fee ((selectSlot_full a).mp he)).le
  | true =>
    have hi := vacancy_bound (hs.hit he)
    have hu := Nat.mul_le_mul_right (skipFee n (cursorWidth a.book.size)) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hu
    have ht : lastFee n (cursorWidth a.book.size) true ≤ skipFee n (cursorWidth a.book.size) :=
      Nat.le_add_right _ _
    rw [hc,he]
    simp only [pickLimit,pickFee]
    omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
