import MathProofs.DyadicRank.BitmapSelectFee

/-! One selection, then at most one staged acquisition. Keep the
selection charge separate so a full table has a charge as well.
The plan is a contract on the requests, never a second survey. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
variable {n p i : ℕ} {a b : Heap n} {P : Plan} {N : Input n}

structure Attempt (n : ℕ) where
  result : Option (ℕ × ℕ × ℕ)
  heap : Heap n
  selection : ℕ

def allocate (a : Heap n) (N : Input n) (p : ℕ) : Attempt n :=
  let r := selectSlot a
  if r.ok then
    let t := acquire a r.index N p
    ⟨t.1.map (fun c => (r.index,c)),t.2,r.cost⟩
  else ⟨none,a,r.cost⟩

theorem allocate_full (h : Full a) (N : Input n) (p : ℕ) :
    allocate a N p = ⟨none,a,pickLimit n a.book.size⟩ := by
  simp [allocate,(selectSlot_full a).mpr h,full_fee h]

structure Issued (P : Plan) (a b : Heap n) (i : ℕ) (t : Ticket n)
    (N : Input n) (p : ℕ) : Prop where
  ready : Ready P b
  placed : Placed a b i t N p
  available : Available a i (request N p)
  first : ∀ j, a.book[j]? = some none → i ≤ j
  start : t.base = base a (request N p)

theorem allocate_spec (ha : Ready P a) (hw : Within P N p) (hf : ¬ Full a) :
    ∃ i b t, allocate a N p = ⟨some (i,fees N p),b,(selectSlot a).cost⟩ ∧
      Issued P a b i t N p := by
  have he : (selectSlot a).ok = true := by
    cases h : (selectSlot a).ok with
    | true => rfl
    | false => exact (hf ((selectSlot_full a).mp h)).elim
  have hs := (selectSlot_spec a).1
  have hu := ha.available (hs.hit he) hw
  obtain ⟨b,t,hb,hp,ht⟩ := acquire_spec ha.valid hu
  refine ⟨(selectSlot a).index,b,t,?_,ha.place hw hp,hp,hu,?_,ht⟩
  · simp only [allocate,ite_eq_left he,hb,Option.map_some]
  · exact fun j hj => (hs.least j (Nat.zero_le _) hj).2

theorem allocate_none (ha : Ready P a) (hw : Within P N p) :
    (allocate a N p).result = none ↔ Full a := by
  by_cases hf : Full a
  · rw [allocate_full hf]
    exact iff_of_true rfl hf
  · obtain ⟨_,_,_,he,_⟩ := allocate_spec ha hw hf
    rw [he]
    exact iff_of_false (by simp) hf

theorem Ready.release (ha : Ready P a) (i : ℕ) : Ready P (Bitmap.release a i).2 := by
  cases h : slot a i with
  | none =>
    rw [(release_reject a i).mpr h]
    exact ha
  | some t =>
    obtain ⟨he,hf⟩ := release_spec ha.valid h
    rw [he]
    exact ha.free hf

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
