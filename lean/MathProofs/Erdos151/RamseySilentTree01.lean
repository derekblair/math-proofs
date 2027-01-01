import MathProofs.Erdos151.RamseySilentTree01d
import MathProofs.Erdos151.RamseySilentTree01p0
import MathProofs.Erdos151.RamseySilentTree01p1

/-! The tree of cases of configuration 1, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 1. -/
def silentTree01 : Tree 14 :=
  (.alt 0 7 ([0, 1, 2, 7] : List (Fin 14))
    (.alt 0 10 ([0, 3, 4, 10] : List (Fin 14))
      (.alt 0 8 ([0, 1, 6, 8] : List (Fin 14))
        (.alt 0 9 ([0, 2, 5, 9] : List (Fin 14))
          (.alt 0 11 ([0, 3, 6, 11] : List (Fin 14))
            (.alt 0 12 ([0, 4, 5, 12] : List (Fin 14))
              (.leaf silentTree01_leaf0)
              (.leaf silentTree01_leaf1)
            )
            (.leaf silentTree01_leaf2)
          )
          (.leaf silentTree01_leaf3)
        )
        (.alt 0 9 ([0, 2, 5, 9] : List (Fin 14))
          (.leaf silentTree01_leaf4)
          (.leaf silentTree01_leaf5)
        )
      )
      (.leaf silentTree01_leaf6)
    )
    (.leaf silentTree01_leaf7)
  )

/-- Every alternative names the blank and a double of configuration 1. -/
theorem silentTree01_well : silentTree01.wellFormed silentConfig01 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 1 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree01_leaves :
    ∀ l ∈ Tree.leaves silentConfig01 [] silentTree01, Leaf.check silentConfig01 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree01, List.mem_append, List.mem_singleton] at hl
  rcases hl with ((((((hl | hl) | hl) | hl) | (hl | hl)) | hl) | hl)
  · subst hl; exact silentTree01_leaf0_checked
  · subst hl; exact silentTree01_leaf1_checked
  · subst hl; exact silentTree01_leaf2_checked
  · subst hl; exact silentTree01_leaf3_checked
  · subst hl; exact silentTree01_leaf4_checked
  · subst hl; exact silentTree01_leaf5_checked
  · subst hl; exact silentTree01_leaf6_checked
  · subst hl; exact silentTree01_leaf7_checked

end Erdos151
