import MathProofs.DyadicRank.StoredFinishCompact

/-! One physical plan from the capacity check through the last
replacement. Subsequent requests read one short word in the slab
without changing it. Only the proof refers to the local views. -/
noncomputable section
namespace DyadicRank.StoredFinish
open Batch (bits lt_two_pow)
open StoredReserve (execute execute_spec absolute absolute_spec plan)
open StoredTranslate (Block)
open Radix.PrimeTape (Entry)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {ws : List ℕ} {s k b B U C l : ℕ} {qs : List ℕ} {d : Bank}

theorem ports (a : Block ws s k) (h : bits B+1 ≤ k)
    (y : Entry → Source ws s) (z : Fin s → ℤ)
    (co : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, Nat.Prime q)
    (hb : ∀ q ∈ qs, q ≤ 2^b) (hs : 2*B < qs.prod) (hk : qs.prod < 2^k)
    (hy : ∀ q ∈ qs, ∀ hq, Good a (bits d.size) U C q (y ⟨q,hq⟩) z)
    (hz : ∀ i, |z i| ≤ (B : ℤ)) (hd : l+ws.sum ≤ d.size) :
    let A := bits d.size
    let t := execute l d (finish a b h y qs hp)
    let ps := (plan A ws (addr A l)).spans
    t.1 = some () ∧ Window l (l+ws.sum) d t.2.1 ∧
      t.2.2 ≤ StoredReserve.fee A ws.length ws.sum + cost a h A U C qs.length ∧
      ∀ i, absolute ps (read a h i) t.2.1 = (z i,t.2.1,(shrink a h).rate A) := by
  intro A t ps
  obtain ⟨g,hg,c,hc,he⟩ := finish_run a h y z co hp hb hs hk hy hz
  obtain ⟨hv,hi,hw,ht⟩ := execute_spec hd (finish a b h y qs hp)
  rw [he] at hv hi ht
  refine ⟨hv,hw,ht.trans_le (Nat.add_le_add_left hc _),?_⟩
  intro i
  have him : StoredReserve.Image l ws g t.2.1 := hi
  obtain ⟨hr,_,_,hprice⟩ := absolute_spec (hd.trans_lt (lt_two_pow _)) (read a h i) him
  rw [read_run a h A z hz hg i] at hr hprice
  exact Prod.ext hr (Prod.ext rfl hprice)

end DyadicRank.StoredFinish
