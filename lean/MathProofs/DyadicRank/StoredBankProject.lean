import MathProofs.DyadicRank.StoredBankFeed
import MathProofs.DyadicRank.StoredWordProject

/-! Feed the normalized words directly to the interpolation code.
The binary entries are supplied separately from the packet stream. -/
noncomputable section
namespace DyadicRank.StoredBank
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (mat project batch replayFee)
open StoredHit (Fits)
variable {I : Type} [LinearOrder I] [Fintype I] {n A b q c k D U : ℕ}
variable [Fact q.Prime] {m s : Bank} {R : I → Finset (Fin n)} {f : Feed I n}

def finish (A b q c k : ℕ) (f : Feed I n) (V : Matrix I (Fin n) ℕ)
    (t : Finset I) (m s : Bank) :=
  let z := pool A b q c k f t m s
  let u := StoredWord.targets b q (Pivot.rows V t) V z.steps
  (u.1,z.mem,z.buf,z.fee+u.2)

theorem finish_spec (hq : q ≤ 2^b) (hf : Supplies q U R f)
    (t : Finset I) (ht : t.card ≤ D) (h : Fits A b c k D m s) :
    let z := finish A b q c k f (mat ℕ R) t m s
    z.1 = Bits.words (project (ZMod q) R t) ∧
      Window c (c+D*(D*b)) m z.2.1 ∧ Window k (k+D*A) s z.2.2.1 ∧
      z.2.2.2 ≤ (batch (ZMod q) R t + replayFee (ZMod q) R t) * (U+rate A b) := by
  let T := fun i : t => R i.val
  obtain ⟨he,hw,hv,hb⟩ := pool_spec hq hf t ht h
  have ha : Pivot.rows (mat ℕ R) t = mat ℕ T := rfl
  have hu : StoredWord.rate b ≤ U+rate A b := by unfold rate; omega
  change (pool A b q c k f t m s).steps = (StoredPivot.run (ZMod q) T).map StoredWord.record at he
  simp only [finish,he,ha]
  simp only [StoredWord.binary q,StoredWord.targets_spec hq,
    Fintype.card_coe,Nat.add_mul]
  refine ⟨rfl,hw,hv,Nat.add_le_add hb ?_⟩
  exact (StoredWord.rows_le b (Fintype.card I) t.card
    (StoredPivot.run (ZMod q) T).length).trans (Nat.mul_le_mul_left _ hu)

end DyadicRank.StoredBank
