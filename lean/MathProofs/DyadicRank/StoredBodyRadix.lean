import MathProofs.DyadicRank.StoredBitServe

/-! Use the product bound directly for wide arithmetic. The address
ledger is independent of this choice of reconstruction width. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredBit.Pins
variable (s : Shape)

def wide := s.digits*s.count + 1

def scan (m : ℕ) (y : Pairs) := Pins.scan s.digits (wide s) s.radius m y s.screened

theorem scan_spec (m : ℕ) (y : Pairs) :
    Matches s.digits (wide s) s.radius m y s.screened (scan s m y) :=
  Pins.scan_spec y m s.screen_range.1
    (fun _ h => ⟨(s.screened_fit h).1,(s.screened_fit h).2.2.le⟩)
    (by unfold wide; have := s.screen_range.2; omega) s.screen_range.2.2

theorem read_eq (y : Pairs) {i m : ℕ} (hi : i < m) :
    Pins.read s.radius (scan s m y) i =
      (signedCRT s.screened s.screen_range.1 s.radius (scaled y i),wide s) := by
  have hk : s.screened.prod < 2 ^ wide s := s.screen_range.2.2
  have hb : s.radius < 2 ^ wide s := by have := s.screen_range.2.1; omega
  have h := Radix.recover_spec s.digits (wide s) s.radius (scaled y i)
    (fun q => (scaled y i q).val) s.screened s.screen_range.1
    (fun _ h => ⟨(s.screened_fit h).1,(s.screened_fit h).2.2.le,rfl⟩)
    s.screen_range.2.1 hk
  have hv := scalar_valid (b := s.digits) y i s.screen_range.1
    (fun _ h => ⟨(s.screened_fit h).1,(s.screened_fit h).2.2.le⟩) hb hk
  rw [Pins.read,(scan_spec s m y).entries i hi]
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd (Wide.finish_spec _ _ _ (hv.lt.trans (hv.prod.trans_lt hk)) hb)
  exact Prod.ext h₁ h₂

end DyadicRank.StoredBody
