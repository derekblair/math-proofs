import MathProofs.DyadicRank.StoredFinishPlayback

/-! The direct odd screen supplies the list. The price is for the
absolute transfers from installation to a compact answer bank.
It does not count the screen, compilation or local arithmetic. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Batch (bits)
open StoredArena (lengths)
open StoredFast (oddBits oddWide odd_fit odd_screen odd_pos)
open StoredReserve (absolute accessFee execute plan)
open StoredTranslate (uniform)
open StoredJet (Family Site)
open WordSieve (bound)
open Radix (requests certified)
open Sieve.Pinned (Rows entry tape_entry_bound)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p M k l : ℕ} {N : Route.Input n} {u d : Bank}

theorem short (B : ℕ) : bits B+1 ≤ oddWide 2 B := by
  obtain ⟨_,hs,hk,_⟩ := odd_screen PrimeTable.direct B
  exact StoredBias.width (hs.trans hk)

def signed (e r L l M : ℕ) (u : Bank) (P : Family n p) (k : ℕ) (d : Bank) :=
  let B := bound n M p
  let b := oddBits 2 B
  let y := issue e b r L B l M u P
  let qs := (PrimeTable.direct.run 2 (requests B)).1
  execute k d (finish (slots n e p b r L B) b (short B) y qs (certified PrimeTable.direct 2 B odd_pos))

def query (e b r L B : ℕ) (i : Site n p) :=
  read (slots n e p b r L B) (short B) (StoredBias.offset i).1

def price (A n e p b r L B : ℕ) :=
  let S := (2+p)*n
  let V := accessFee A 8 7 (oddWide 2 B)
  let W := accessFee A 8 7 (bits B+1)
  StoredReserve.fee A 8 (lengths n e p b r L B).sum +
    (requests B*(uniform A n p b L+S*(V+accessFee A 8 5 b+V))+S*(V+W))

def Reply (N : Route.Input n) (w : Rows n p) (M e r L k : ℕ)
    (d : Bank) (t : Option Unit × Bank × ℕ) : Prop :=
  let B := bound n M p
  let b := oddBits 2 B
  let ws := lengths n e p b r L B
  let A := bits d.size
  let ps := (plan A ws (addr A k)).spans
  t.1 = some () ∧ Window k (k+ws.sum) d t.2.1 ∧
    t.2.2 ≤ price A n e p b r L B ∧ ∀ i : Site n p,
      absolute ps (query e b r L B i) t.2.1 =
        (entry N w i.1 i.2,t.2.1,accessFee A 8 7 (bits B+1))

set_option maxHeartbeats 3600000 in
theorem signed_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (e r L : ℕ)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (hi : StoredTraffic.Image l M w u) (P : Family n p) :
    let B := bound n M p
    let b := oddBits 2 B
    (∀ q : Radix.PrimeTape.Entry, q.val ≤ 2^b → (16 : ZMod q.val) ≠ 0 → StoredPhysical.Valid N L q.val (P q)) →
    k+(lengths n e p b r L B).sum ≤ d.size →
      Reply N w M e r L k d (signed e r L l M u P k d) := by
  intro B b hP hd
  let A := bits d.size
  let qs := (PrimeTable.direct.run 2 (requests B)).1
  let y := issue e b r L B l M u P
  let a := slots n e p b r L B
  obtain ⟨co,hs,hk,ho⟩ := odd_screen PrimeTable.direct B
  have hb := odd_fit PrimeTable.direct 2 B
  have hy : ∀ q ∈ qs, ∀ hq, Good a A (uniform A n p b L) (accessFee A 8 5 b) q
      (y ⟨q,hq⟩) (target N w) := by
    intro q h hq
    exact issue_good A e r B w hw hi ⟨q,hq⟩ (hb q h) P (hP ⟨q,hq⟩ (hb q h) (ho q h))
  have hz : ∀ i, |target N w i| ≤ (B : ℤ) :=
    fun i => tape_entry_bound o N hn w hm hw (StoredBias.locate i).1
  obtain ⟨hv,hwnd,hc,hread⟩ := ports a (short B) y (target N w) co
    (certified PrimeTable.direct 2 B odd_pos) hb hs hk hy hz hd
  have ht : qs.length = requests B := Radix.PrimeTape.Shift.supplied PrimeTable.direct 2 B odd_pos
  rw [ht] at hc
  refine ⟨hv,hwnd,hc,?_⟩
  intro i
  have he := hread (StoredBias.offset i).1
  simp only [StoredBias.offset_eq,target,StoredBias.locate_number] at he
  unfold query
  rw [StoredBias.offset_eq]
  exact he

end DyadicRank.StoredFinish
