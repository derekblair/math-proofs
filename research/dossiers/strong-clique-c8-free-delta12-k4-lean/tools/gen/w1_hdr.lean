module

public import K4D12.Ex9_27
public import K4D13.Wall1_D13

/-!
  `K4D12.Wall1_D12`: **Corollary 2.2** of `PROOF_K4D12.md` (`h_D12 = (0,3,10,21,27,39,42,56)`,
  superadditive; exterior bound `e(H - U) ≤ h_D12 T`), the `T ≥ 4` cells at `Δ = 12`, and the
  `T = 3` dispatch (cells `|U| ≤ 3`, and `|U| = 4` via `Cell43`). Native, Neon review pending.
  Helpers below are copied from `K4D13.Wall1_D13` (private there) with `h_D13 ↦ h_D12`.
-/

namespace K4D12

open SimpleGraph KGen KGLow

@[expose] public section

