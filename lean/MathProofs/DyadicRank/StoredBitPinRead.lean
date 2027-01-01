import MathProofs.DyadicRank.StoredBitPinRun

/-! Signed readback of any site, including a site whose input weight
vanishes. The arithmetic scan is independent of program legality.
Only the interpretation as a marked tangent needs that condition. -/
namespace DyadicRank.StoredBit
namespace Pins

def read {k : ℕ} (B : ℕ) (f : Frame k) (i : ℕ) :=
  Wide.finish k B (load f.bank i)

/-- Store neither a derivative program nor a copy per site. The
adjoint vector is formed outside the index function. -/
def fromJobs (jobs : (q : ℕ) → Job q) (addr : ℕ → ℕ → ℕ) : Pairs := fun q =>
  let j := jobs q
  let g := (Heap.backward (Heap.emit j.base j.val j.code) j.code.length j.out).1
  fun i => (j.val (addr q i), g (addr q i))

end Pins

namespace Shape
open Pins
variable (s : Shape)

def pinScan (n : ℕ) (y : Pairs) :=
  scan s.digits s.machine.word s.radius n y s.screened

theorem pinScan_spec (n : ℕ) (y : Pairs) :
    Matches s.digits s.machine.word s.radius n y s.screened (s.pinScan n y) :=
  scan_spec y n s.screen_range.1 (fun _ h =>
    ⟨(s.screened_fit h).1, (s.screened_fit h).2.2.le⟩)
    (by have := s.crt_fit; omega) s.crt_fit.2

theorem pinRead_eq (y : Pairs) {i n : ℕ} (hi : i < n) :
    Pins.read s.radius (s.pinScan n y) i =
      (signedCRT s.screened s.screen_range.1 s.radius (scaled y i), s.machine.word) := by
  have h := Radix.recover_spec s.digits s.machine.word s.radius (scaled y i)
    (fun q => (scaled y i q).val) s.screened s.screen_range.1
    (fun _ h => ⟨(s.screened_fit h).1, (s.screened_fit h).2.2.le, rfl⟩)
    s.crt_fit.1 s.crt_fit.2
  have hv := scalar_valid (b := s.digits) (k := s.machine.word) (B := s.radius) y i
    s.screen_range.1 (fun _ h => ⟨(s.screened_fit h).1, (s.screened_fit h).2.2.le⟩)
    (by have := s.crt_fit; omega) s.crt_fit.2
  rw [Pins.read, (s.pinScan_spec n y).entries i hi]
  have hf := congrArg Prod.fst h
  have hc := congrArg Prod.snd (Wide.finish_spec _ _ _ (hv.lt.trans (hv.prod.trans_lt s.crt_fit.2))
    (show s.radius < 2 ^ s.machine.word by have := s.crt_fit; omega))
  exact Prod.ext hf hc

theorem pinRead_jobs (jobs : (q : ℕ) → Job q) (addr : ℕ → ℕ → ℕ) {i n : ℕ} (hi : i < n) :
    Pins.read s.radius (s.pinScan n (fromJobs jobs addr)) i =
      (s.recover jobs (fun q => addr q i), s.machine.word) :=
  s.pinRead_eq (fromJobs jobs addr) hi

theorem pinRead_marked (jobs : (q : ℕ) → Job q) (addr : ℕ → ℕ → ℕ)
    {n : ℕ} (z : ℕ → ℤ) (hz : ∀ i < n, |z i| ≤ s.radius)
    (h : ∀ q ∈ s.screened, (jobs q).legal ∧ ∀ i < n,
      addr q i ∈ (jobs q).inputs ∧ (jobs q).marked (addr q i) = (z i : ZMod q)) :
    ∀ i < n, Pins.read s.radius (s.pinScan n (fromJobs jobs addr)) i = (z i, s.machine.word) := by
  intro i hi
  rw [s.pinRead_jobs jobs addr hi, s.recover_eq jobs (fun q => addr q i) (z i) (hz i hi)
    (fun q hq => ⟨(h q hq).1, (h q hq).2 i hi⟩)]

theorem pinCursor {n : ℕ} (hn : n ≤ (s.p + 2) * s.n) :
    n * s.machine.word < 2 ^ s.machine.address := by
  have h : n ≤ s.cells := by unfold cells ledger; omega
  exact (Nat.mul_le_mul_right _ h).trans_lt s.bit_cursor

end Shape
end DyadicRank.StoredBit
