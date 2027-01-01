import MathProofs.DyadicRank.BitmapResident

/-! Use the original staged counter and replay. In particular the
specification's request is never a second measurement in the loader.
Only the two accounting totals leave the heap on success. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request)
variable {n i p : ℕ} {a : Heap n} {N : Input n}

def load (a : Heap n) (i : ℕ) (N : Input n) (p : ℕ) :=
  Reservation.stage N p (test a i) (fun b => Pool.start (store a b))
    (fun b k w => install a i (Reservation.table w) (ticket b k w))

def acquire (a : Heap n) (i : ℕ) (N : Input n) (p : ℕ) : Option (ℕ × ℕ) × Heap n :=
  match load a i N p with
  | none => (none,a)
  | some z => (some z.2,z.1)

def fees (N : Input n) (p : ℕ) :=
  (Forward.price N p,Growth.surcharge N p + Scratch.surcharge N p + Reservation.surcharge N p)

theorem acquire_reject (ha : Valid a) (i : ℕ) (N : Input n) (p : ℕ) :
    acquire a i N p = (none,a) ↔ ¬ Available a i (request N p) := by
  by_cases h : Available a i (request N p)
  · have ht := (test_iff ha i _).mpr h
    simp [acquire,load,Reservation.stage_eq,ht,h]
  · have hf := mt (test_iff ha i (request N p)).mp h
    exact ⟨fun _ => h,fun _ => by simp only [acquire,load,Reservation.stage_eq,ite_eq_right hf]⟩

theorem acquire_spec (ha : Valid a) (h : Available a i (request N p)) :
    ∃ b t, acquire a i N p = (some (fees N p),b) ∧ Placed a b i t N p ∧
      t.base = base a (request N p) := by
  have hs := found ha h
  obtain ⟨hv,hr⟩ := hs.room ha
  have hw := Pool.fill_spec hv hr
  simp only [acquire,load,Reservation.stage_eq,ite_eq_left ((test_iff ha i _).mpr h)]
  exact ⟨_,_,rfl,placed ha hs hw,rfl⟩

theorem acquire_iff (ha : Valid a) (i : ℕ) (N : Input n) (p : ℕ) :
    (∃ b t, acquire a i N p = (some (fees N p),b) ∧ Placed a b i t N p) ↔
      a.book[i]? = some none ∧ (∃ j, Hole a.heads (eligible N p).card j) ∧
        ∃ j, Hole a.data (Packed.imageCount N p) j := by
  rw [← (Pool.request_eq N p).1,← (Pool.request_eq N p).2]
  change _ ↔ Available a i (request N p)
  constructor
  · rintro ⟨b,t,hb,_⟩
    by_contra hn
    rw [(acquire_reject ha i N p).mpr hn] at hb
    cases hb
  · intro h
    obtain ⟨b,t,hb,hp,_⟩ := acquire_spec ha h
    exact ⟨b,t,hb,hp⟩

theorem acquire_again (ha : Valid a) {t : Ticket n} (h : Resident a i t N p) :
    let b := (release a i).2
    ∃ c s, acquire b i N p = (some (fees N p),c) ∧ Placed b c i s N p ∧
      s.h0.val ≤ t.h0.val ∧ s.d0.val ≤ t.d0.val := by
  have hr := reuse ha h.ticket
  obtain ⟨he,hb⟩ := release_spec ha h.ticket
  rw [he,h.count] at hr
  obtain ⟨c,s,hc,hs,hbase⟩ := acquire_spec hb.valid hr.1
  rw [he]
  exact ⟨c,s,hc,hs,by rw [Ticket.h0,hbase]; exact hr.2.1,by rw [Ticket.d0,hbase]; exact hr.2.2⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
