import MathProofs.DyadicRank.StoredBankRows

/-! A packet supplier takes only the chosen identifiers. The tree
can use either local row indices or the bit-addressed head pass. -/
noncomputable section
namespace DyadicRank.StoredBank
open StoredHit (Fits)
open StoredPivot (active batch)
open StoredStream (sorted indexed packet)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] {n q A b c k D U : ℕ}
variable [Fact q.Prime] {m s : Bank}

abbrev Feed (I : Type) (n : ℕ) := (t : Finset I) → List (Fin n × Finset t) × ℕ

def Supplies (q U : ℕ) [Fact q.Prime] (R : I → Finset (Fin n)) (f : Feed I n) :=
  ∀ t : Finset I, let T := fun i : t => R i.val
    (f t).1 = ((active T).sort (· ≤ ·)).map (packet T) ∧
    (f t).2 ≤ batch (ZMod q) R t * U

def localRows (L : I → List (Fin n)) : Feed I n :=
  fun t => indexed (fun i : t => L i.val)

theorem localRows_spec (q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n)) :
    Supplies q (StoredStream.width n) R (localRows (sorted R)) := by
  intro t
  let T := fun i : t => R i.val
  refine ⟨?_,StoredStream.indexed_le q T⟩
  change (indexed (sorted T)).1 = _
  rw [StoredStream.indexed_eq]
  exact (StoredStream.stream_spec T).1

def pool (A b q c k : ℕ) (f : Feed I n) (t : Finset I) (m s : Bank) :=
  let a := f t
  let z := run A b q c k a.1 m s
  { z with fee := a.2+z.fee }

theorem pool_spec (hq : q ≤ 2^b) {R : I → Finset (Fin n)} {f : Feed I n}
    (hf : Supplies q U R f) (t : Finset I) (ht : t.card ≤ D) (h : Fits A b c k D m s) :
    let z := pool A b q c k f t m s
    z.steps = (StoredPivot.run (ZMod q) (fun i : t => R i.val)).map StoredWord.record ∧
      Window c (c+D*(D*b)) m z.mem ∧ Window k (k+D*A) s z.buf ∧
      z.fee ≤ batch (ZMod q) R t * (U+rate A b) := by
  have hd : Fintype.card t ≤ D := (Fintype.card_coe t).trans_le ht
  have hm := Nat.add_le_add_left (Nat.mul_le_mul hd (Nat.mul_le_mul_right b hd)) c
  have hs := Nat.add_le_add_left (Nat.mul_le_mul_right A hd) k
  have h' : Fits A b c k (Fintype.card t) m s := ⟨h.pos,hm.trans h.matrix,
    hm.trans_lt h.endMatrix,hs.trans_lt h.endList,hs.trans h.list⟩
  obtain ⟨ha,hc⟩ := hf t
  obtain ⟨he,hw,hv,hb⟩ := run_spec hq (fun i : t => R i.val) h'
  simp only [pool,ha,Nat.mul_add]
  exact ⟨he,hw.widen le_rfl hm,hv.widen le_rfl hs,Nat.add_le_add hc hb⟩

end DyadicRank.StoredBank
