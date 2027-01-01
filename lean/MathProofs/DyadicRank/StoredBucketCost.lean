import MathProofs.DyadicRank.StoredBucketRun
import MathProofs.DyadicRank.StoredWalkBits

/-! Actual file-pair and packed occurrence probes, including initialization
and the last nonzero node in every row. The node reads in the stamp account
are the same transfers. Do not charge them a second time. -/
noncomputable section
namespace DyadicRank.StoredWalk.Bucket
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit
open File (shape)
open Batch (bits bits_mono)
variable {p n M : ℕ} {u b : Bank} {N : Graph n} {z : Pattern.Weight p n}

theorem widths (s : Shape) :
    bits s.n ≤ width s ∧ width s ≤ s.logSize ∧ s.logSize ≤ s.machine.word := by
  have hw := bits_mono (show s.e+s.n ≤ s.n+s.e+1 by omega)
  have hu := s.unit_le.2.1
  have hp := Nat.le_mul_of_pos_right s.precision s.precision_pos
  refine ⟨bits_mono (by omega), by unfold width Shape.logSize; omega, ?_⟩
  change s.logSize ≤ s.precision^2
  rw [sq]
  exact le_trans (by unfold Shape.precision; omega) hp

theorem addressable (s : Shape) :
    span s < 2^s.machine.address ∧
    File.front s.p s.n s.M + (s.e+s.n)*File.stride s.n < 2^s.machine.address := by
  obtain ⟨_,hw,hp⟩ := widths s
  obtain ⟨hf,hn⟩ := fields_fit s
  have h₁ : base s.n s.e ≤ s.cells := by unfold base Shape.cells StoredBit.words; omega
  have h₂ : (s.p+2)*s.n + 2*(s.e+s.n) ≤ s.cells := by
    unfold Shape.cells Shape.ledger StoredBit.words
    omega
  have hs : File.stride s.n ≤ 2*s.machine.word := by
    have := s.log_min
    unfold File.stride
    omega
  refine ⟨(Nat.mul_le_mul h₁ (hw.trans hp)).trans_lt s.bit_cursor, ?_⟩
  have h₃ := Nat.add_le_add (Nat.mul_le_mul_left ((s.p+2)*s.n) hf)
    (Nat.mul_le_mul_left (s.e+s.n) hs)
  rw [Nat.mul_left_comm (s.e+s.n), ← Nat.mul_assoc 2, ← Nat.add_mul] at h₃
  exact h₃.trans_lt ((Nat.mul_le_mul_right _ h₂).trans_lt s.bit_cursor)

def probes (p n M : ℕ) (u b : Bank) :=
  let a := ingest p n M u b
  let r := rows p n M u b
  a.probes + (a.reads+a.writes+r.2)*width (shape p n M u)

theorem probes_eq (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) :
    probes p n M u b = (raw N+n)*(bits n+bits n) +
      (2*n+6*raw N)*width (shape p n M u) := by
  obtain ⟨ha,hu,hp,_⟩ := ingest_spec h hb
  dsimp only [probes]
  rw [hp, ha.reads, ha.writes, hu, (rows_spec h hb).2]
  congr 2
  omega

theorem probes_le (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) :
    probes p n M u b ≤ (4*n+8*raw N)*(shape p n M u).logSize := by
  obtain ⟨hn,hw,_⟩ := widths (shape p n M u)
  have ha : bits n ≤ (shape p n M u).logSize := hn.trans hw
  rw [probes_eq h hb]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ha ha))
    (Nat.mul_le_mul_left _ hw)).trans_eq (by ring)

def work (p n M : ℕ) (u b : Bank) :=
  let a := ingest p n M u b
  let t := (rows p n M u b).1
  a.reads + a.writes + t.reads + t.writes + (Stamp.measure t).2

theorem saved (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) :
    work p n M u b + 3*n = setup N := by
  obtain ⟨ha,hu,_,_⟩ := ingest_spec h hb
  dsimp only [work]
  rw [ha.reads, ha.writes, hu, (rows_spec h hb).1, h.read.1, Stamp.measure_eq,
    ← Stamp.setup_eq, (Stamp.fits N).1]
  dsimp only
  omega

def price (p n M : ℕ) (u b : Bank) (G : Graph n) (y : Pattern.Weight p n) :=
  let s := shape p n M u
  (work p n M u b + 2*(n + raw G) + s.count*((p+2)*n) +
    (s.screened.map (service s G y)).sum) * s.tariff + fine s G y * smallRate s

theorem price_eq (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) :
    price p n M u b N z + 3*n*(shape p n M u).tariff = priced (shape p n M u) N z := by
  dsimp only [price, priced, coarse, File.shape]
  rw [← saved h hb]
  ring

theorem result (h : File.Valid M u N z) (hb : span (shape p n M u) ≤ b.size) (hp : 0 < p) :
    let s := shape p n M u
    (∀ j, pin p n M u b j = Pattern.target N z j) ∧
    (∀ r : Pattern.Role p, ∑ x, pin p n M u b (r,x) = Raw.mass (Raw.maps (Pattern.edges p) N true) z) ∧
    price p n M u b N z ≤
      (constant p * (16 * Shape.heapFactor p)^8) * extent s N * s.logSize ^ 8 := by
  obtain ⟨ha,ht⟩ := pins h hb hp
  exact ⟨ha,ht,((Nat.le_add_right _ _).trans_eq (price_eq h hb)).trans (log_bound _ _ _)⟩

end DyadicRank.StoredWalk.Bucket
