import MathProofs.DyadicRank.FlatCappedHold

/-! Read and release on the returned tape, including after an
intervening refusal. Every other read still sees its previous value. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth)
variable {A B w : ℕ} {x : Word w} {front rest ops : List Op} {r : (Bool × Deck) × ℕ}

theorem Receipt.release_first (f : Receipt A B front rest r x) :
    let d := r.1.2
    let u := checkout d.slots d.bits d.tape 0 w
    u.1.1 = some x ∧ u.1.2.length = footprint front ∧
      r.2+u.2 ≤ cappedPrice A w front rest ∧
      ∃ q : Pool d.slots d.bits, Matches q (front.foldl Demand.next start) ∧
        Image 0 q d.tape.toArray ∧ Changed 0 d.tape.toArray u.1.2.toArray (q.close 0) ∧
        (q.close 0).pos d.slots+w = q.pos d.slots ∧
        (∀ j, (q.close 0).read 0 j = none) ∧
        ∀ j, j ≠ 0 → ∀ v, (q.close 0).read j v = q.read j v := by
  obtain ⟨q,g,e,hx⟩ := f.held
  obtain ⟨hv,h,hp,hs,hz,ha⟩ := checkout_head (d := r.1.2) g hx
  exact ⟨hv,h.frame.size.trans f.size,(Nat.add_le_add_left hp _).trans f.cost,
    q,e,g,h,hs,hz,ha⟩

theorem checkout_iff (ha : B+1 = 2^A) (hw : 0 < w) (x : Word w)
    (ho : positive ops) (hi : Op.drop 0 ∉ ops) :
    let d := (finiteRun A blank (.put w x :: ops)).1.2
    (checkout d.slots d.bits d.tape 0 w).1.1 = some x ↔ cursorWidth w+w ≤ B := by
  by_cases hs : cursorWidth w+w ≤ B
  · obtain ⟨_,_,_,h⟩ := capped_word ha hw x hs ho hi
    exact iff_of_true h.release_first.1 hs
  · rw [first_refused ha x ops (Nat.lt_of_not_ge hs)]
    exact iff_of_false (by change none ≠ some x; exact fun h => by cases h) hs

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
