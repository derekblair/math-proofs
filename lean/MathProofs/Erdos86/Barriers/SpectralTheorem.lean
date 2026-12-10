import MathProofs.Erdos86.Barriers.GreenSandersSlices
import MathProofs.Erdos86.Barriers.ArithConcentration

/-!
# SPECTRAL.md's Theorem

`GreenSandersDir`, and with it the three assertions of SPECTRAL.md's Theorem (`Spectral_main`,
`Spectral_bounded` and `Spectral_linear`), with no hypothesis: `GreenSandersSlices` derives them
from Green–Sanders Lemma 5.3 (`ArithConnectedConcentration`), and `ArithConcentration` proves it.
-/

namespace MathProofs.Erdos86.Barriers

/-- **Green–Sanders quantitative idempotent theorem, direction form** (`GreenSandersDir`): every
direction predicate of algebra norm at most `M` is a Boolean function of membership in at most
`k(M)` affine cosets, with `k(M)` independent of `n`. -/
theorem greenSandersDir : GreenSandersDir :=
  greenSandersDir_of_concentration GreenSanders.arithConnectedConcentration

/-- **SPECTRAL.md, Theorem**, first assertion. -/
theorem spectral_main : Spectral_main :=
  spectral_main_of_concentration GreenSanders.arithConnectedConcentration

/-- **SPECTRAL.md, Theorem**, "In particular". -/
theorem spectral_bounded : Spectral_bounded :=
  spectral_bounded_of_concentration GreenSanders.arithConnectedConcentration

/-- **SPECTRAL.md, Theorem**, "More explicitly". -/
theorem spectral_linear : Spectral_linear :=
  spectral_linear_of_concentration GreenSanders.arithConnectedConcentration

end MathProofs.Erdos86.Barriers
