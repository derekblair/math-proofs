import MathProofs.Erdos151.RamseyPackLower
import MathProofs.Erdos151.RamseyActiveExamples

/-! Positive controls for the earlier floors. At order 22 the cap
here is seven, distinct from the cap-six example at 60 edges. -/
open Finset
namespace Erdos151.FloorExamples
open ActiveCuts.RowMasks.CutSearch.PackedCuts

set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

theorem six17 : ∃ G : SimpleGraph (Fin 17), Thin G univ 6 ∧ mass G univ = 2 * 25 :=
  witness_of_checks (E := bitGraph 17 mask17_25_0) (e := 25) (k := 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem six18 : ∃ G : SimpleGraph (Fin 18), Thin G univ 6 ∧ mass G univ = 2 * 30 :=
  witness_of_checks (E := bitGraph 18 mask18_30_0) (e := 30) (k := 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seven22 : ∃ G : SimpleGraph (Fin 22), Thin G univ 7 ∧ mass G univ = 2 * 42 :=
  witness_of_checks (E := bitGraph 22
    [1181698, 328705, 1320976, 17440, 655876, 65800, 16768, 8768, 32864, 32912,
     1052682, 528389, 199680, 688260, 98376, 25344, 1069090, 12305, 2097158,
     2107408, 2163717, 1835008]) (e := 42) (k := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seven23 : ∃ G : SimpleGraph (Fin 23), Thin G univ 7 ∧ mass G univ = 2 * 49 :=
  witness_of_checks (E := bitGraph 23
    [2230274, 328705, 3418128, 17440, 655876, 65800, 2376064, 1057344, 1081440,
     32912, 2101258, 528389, 199680, 688260, 1146952, 25344, 2117666, 12305,
     4194374, 4204560, 4211076, 4260933, 3932160]) (e := 49) (k := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem seven24 : ∃ G : SimpleGraph (Fin 24), Thin G univ 7 ∧ mass G univ = 2 * 56 :=
  witness_of_checks (E := bitGraph 24
    [4727424, 6820160, 542736, 17440, 4456484, 131096, 1378306, 2262017, 1155074,
     2199553, 69768, 4235332, 1181186, 2361601, 4587532, 265088, 132928, 86176,
     57424, 8388615, 8393024, 8397442, 8407059, 7864320]) (e := 56) (k := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Erdos151.FloorExamples
