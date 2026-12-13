import MathProofs.C8StrongClique.Special
import MathProofs.C8StrongClique.Cases5

namespace C8Profile
open C8Skeleton
set_option maxHeartbeats 0
set_option maxRecDepth 50000

def plan5_0_5 : Plan 5 :=
  ⟨[⟨1,3,2737333249⟩,⟨1,5,2772984321⟩,⟨1,7,2808627713⟩,⟨1,9,2844148225⟩,⟨3,5,2772983843⟩,⟨3,7,2808627235⟩,⟨3,9,2844147747⟩,⟨5,7,2808619077⟩,⟨5,9,2844139589⟩,⟨7,9,2844008551⟩],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []]⟩

theorem plan5_0_5_bound : Closed 5 [342, 1, 345, 4, 357, 16, 405, 64, 597, 256] 5 :=
  closePlan plan5_0_5 (by decide +kernel) (by decide +kernel)

end C8Profile
