import MathProofs.DyadicRank.StoredBitBack
import MathProofs.DyadicRank.StoredBitFold
import MathProofs.DyadicRank.StoredBitPinRead

/-! One packed run per screened modulus produces the two input words
for every site of the shared signed scan. Each site may have a different
list of integer summands, but all sites share the same grouped code. -/
noncomputable section
namespace DyadicRank.StoredBit.Shape
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open DyadicRank.StoredBit.Stream

structure Plan where
  body : (q : ℕ) → Code (ZMod q)
  source : ℕ → List ℕ → ℕ
  site : ℕ → ℕ → ℕ

variable (s : Shape) (f : Plan) (b : Bank)

def program (q : ℕ) := total (f.body q) (f.source q) (partitions s.p)

def pairs : Pins.Pairs := fun q =>
  let t := s.program f q
  let a := (play s.machine.word b t.code t.out).1
  fun i => (field q s.machine.word a (f.site q i), field q s.machine.word a (f.site q i + 1))

def need (q : ℕ) := cursor (f.body q) + 2 + 6 * (partitions s.p).length

theorem word_fit {q : ℕ} (hq : q ∈ s.screened) :
    q < 2 ^ s.machine.word ∧ s.cells < 2 ^ s.machine.word := by
  have h₁ := s.unit_le
  have h₂ : s.precision ≤ s.machine.word := by
    change s.precision ≤ s.precision ^ 2
    rw [sq]
    exact Nat.le_mul_of_pos_right _ s.precision_pos
  exact ⟨(s.screened_fit hq).2.2.trans_le (Nat.pow_le_pow_right (by decide)
    ((show s.digits ≤ s.precision by unfold precision; omega).trans h₂)),
    (Batch.lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide)
      (s.cells_digits.trans ((show s.unitSize ≤ s.precision by unfold precision; omega).trans h₂)))⟩

def realizes (ts : ℕ → Mix.Terms) (n q : ℕ) :=
  legal (f.body q) ∧ ∀ i < n, f.site q i ∈ leaves (f.body q) ∧
    ∀ a ∈ partitions s.p, f.source q a ∈ live (f.body q) ∧
      mark (f.site q i) (f.body q) (f.source q a) = Mix.branch (ZMod q) (ts i) a

theorem pairs_eq {ts : ℕ → Mix.Terms} {i n q : ℕ} (hi : i < n)
    (ht : ∀ a ∈ ts i, a.1.length = s.p)
    (hq : q ∈ s.screened) (h : s.realizes f ts n q)
    (hc : s.need f q ≤ s.cells) (hb : s.need f q * s.machine.word ≤ b.size) :
    Pins.scaled (s.pairs f b) i q = (Mix.distinctSum (ts i) : ZMod q) := by
  let : NeZero q := ⟨(s.screened_fit hq).1.ne_zero⟩
  obtain ⟨hl, hm, ho, hd⟩ := total_distinct (f.body q) (f.source q) s.p (f.site q i)
    (ts i) ht h.1 (h.2 i hi).1 (h.2 i hi).2
  have he : cursor (s.program f q).code = s.need f q := total_cost ..
  rw [← he] at hb hc
  exact (play_spec (s.word_fit hq).1 hl (hc.trans_lt (s.word_fit hq).2) hb ho hm).1.trans hd

theorem serve {ts : ℕ → Mix.Terms} {n : ℕ}
    (ht : ∀ i < n, ∀ a ∈ ts i, a.1.length = s.p)
    (hz : ∀ i < n, |Mix.distinctSum (ts i)| ≤ s.radius)
    (h : ∀ q ∈ s.screened, s.realizes f ts n q ∧ s.need f q ≤ s.cells ∧
      s.need f q * s.machine.word ≤ b.size) :
    ∀ i < n, Pins.read s.radius (s.pinScan n (s.pairs f b)) i =
      (Mix.distinctSum (ts i), s.machine.word) := by
  intro i hi
  rw [s.pinRead_eq _ hi]
  refine Prod.ext ?_ rfl
  refine signedCRT_exact _ _ (fun q hq => (s.screened_fit hq).1.ne_zero)
    _ s.screen_range.2.1 _ _ (hz i hi) ?_
  intro q hq
  obtain ⟨hl, hc, hb⟩ := h q hq
  exact s.pairs_eq f b hi (ht i hi) hq hl hc hb

end DyadicRank.StoredBit.Shape
