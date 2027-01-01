import MathProofs.DyadicRank.BitmapIntervalFee
import MathProofs.DyadicRank.BitmapReturn

/-! Run a signed query with automatic placement and immediate
release. The selection fee is paid once, even on a full table. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (pay)
variable {n p : ℕ} {a b : Heap n} {P : Plan} {N : Input n}

theorem Ready.restore (ha : Ready P a) (hr : Returned a b) : Ready P b := by
  refine ⟨hr.valid,?_,?_,?_,?_⟩
  · rw [hr.book,ha.slots]
  · rw [hr.heads,ha.heads]
  · rw [hr.data,ha.data]
  · intro i t ht
    exact ha.live i t ((hr.keeps i).same.symm.trans ht)

def serve (a : Heap n) (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let z := allocate a N p
  match z.result with
  | none => (none,z.heap,z.selection)
  | some (i,c) => (resume z.heap i σ M w old c,(release z.heap i).2,z.selection)

theorem serve_full (h : Full a) (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :
    serve a σ N M w old = (none,a,pickLimit n a.book.size) := by
  rw [serve,allocate_full h]

theorem serve_spec (ha : Ready P a) (hq : Within P N p) (hf : ¬ Full a)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y b, serve a σ N M w old = (some y,b,(selectSlot a).cost) ∧ Returned a b ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + intervalFee a N p := by
  obtain ⟨i,c,t,he,h⟩ := allocate_spec ha hq hf
  obtain ⟨y,hy,hc⟩ := h.placed.reader.balance σ M w old
  obtain ⟨hr,hu⟩ := release_spec h.ready.valid h.placed.reader.ticket
  obtain ⟨hv,hb⟩ := reservation_bound σ o N hn M w hm hw old hc
  exact ⟨y,clearSlot c i t,by simp only [serve,he,hy,hr],
    returned ha.valid h.available.1 h.placed hu,hv,
    hb.trans (Nat.add_le_add_left (h.charge_le ha) _)⟩

def runQuery (a : Heap n) (σ : PrimeTable.Screening) (N : Input n)
    (M : ℕ) (w : Rows n p) (old : InitialBank (WordSieve.bound n M p)) :=
  let z := serve a σ N M w old
  (z.1.map (pay z.2.2),z.2.1)

theorem runQuery_spec (ha : Ready P a) (hq : Within P N p) (hf : ¬ Full a)
    (σ : PrimeTable.Screening) (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p)) :
    ∃ y b, runQuery a σ N M w old = (some y,b) ∧ Ready P b ∧ Returned a b ∧
      y.1 = (fun j => entry N w j.1 j.2) ∧
      y.2 + reservationSaving N p ≤ reservationLimit σ N M p + P.fee n := by
  obtain ⟨y,b,he,hr,hv,hc⟩ := serve_spec ha hq hf σ o hn M w hm hw old
  refine ⟨pay (selectSlot a).cost y,b,by simp only [runQuery,he,Option.map_some],
    ha.restore hr,hr,hv,?_⟩
  change y.2 + (selectSlot a).cost + _ ≤ _
  rw [Nat.add_right_comm]
  exact (Nat.add_le_add_right hc _).trans
    ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left (ha.fee hq) _))

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
