import MathProofs.Erdos151.RamseySilentTree13d
import MathProofs.Erdos151.RamseySilentTree13p0
import MathProofs.Erdos151.RamseySilentTree13p1
import MathProofs.Erdos151.RamseySilentTree13p2
import MathProofs.Erdos151.RamseySilentTree13p3
import MathProofs.Erdos151.RamseySilentTree13p4
import MathProofs.Erdos151.RamseySilentTree13p5

/-! The tree of cases of configuration 13, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 13. -/
def silentTree13 : Tree 15 :=
  (.alt 0 7 ([0, 1, 5, 7] : List (Fin 15))
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 15))
      (.alt 0 9 ([0, 2, 3, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.alt 0 11 ([0, 3, 4, 11] : List (Fin 15))
            (.alt 0 12 ([0, 3, 6, 12] : List (Fin 15))
              (.alt 0 13 ([0, 4, 5, 13] : List (Fin 15))
                (.alt 0 14 ([0, 5, 6, 14] : List (Fin 15))
                  (.leaf silentTree13_leaf0)
                  (.leaf silentTree13_leaf1)
                )
                (.leaf silentTree13_leaf2)
              )
              (.leaf silentTree13_leaf3)
            )
            (.alt 0 12 ([0, 3, 6, 12] : List (Fin 15))
              (.alt 0 13 ([0, 4, 5, 13] : List (Fin 15))
                (.alt 0 14 ([0, 5, 6, 14] : List (Fin 15))
                  (.leaf silentTree13_leaf4)
                  (.leaf silentTree13_leaf5)
                )
                (.leaf silentTree13_leaf6)
              )
              (.leaf silentTree13_leaf7)
            )
          )
          (.leaf silentTree13_leaf8)
        )
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.leaf silentTree13_leaf9)
          (.leaf silentTree13_leaf10)
        )
      )
      (.alt 0 9 ([0, 2, 3, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.leaf silentTree13_leaf11)
          (.leaf silentTree13_leaf12)
        )
        (.leaf silentTree13_leaf13)
      )
    )
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 15))
      (.alt 0 9 ([0, 2, 3, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.leaf silentTree13_leaf14)
          (.leaf silentTree13_leaf15)
        )
        (.leaf silentTree13_leaf16)
      )
      (.leaf silentTree13_leaf17)
    )
  )

/-- Every alternative names the blank and a double of configuration 13. -/
theorem silentTree13_well : silentTree13.wellFormed silentConfig13 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 13 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree13_leaves :
    ∀ l ∈ Tree.leaves silentConfig13 [] silentTree13, Leaf.check silentConfig13 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree13, List.mem_append, List.mem_singleton] at hl
  rcases hl with ((((((((hl | hl) | hl) | hl) | (((hl | hl) | hl) | hl)) | hl) | (hl | hl)) | ((hl | hl) | hl)) | (((hl | hl) | hl) | hl))
  · subst hl; exact silentTree13_leaf0_checked
  · subst hl; exact silentTree13_leaf1_checked
  · subst hl; exact silentTree13_leaf2_checked
  · subst hl; exact silentTree13_leaf3_checked
  · subst hl; exact silentTree13_leaf4_checked
  · subst hl; exact silentTree13_leaf5_checked
  · subst hl; exact silentTree13_leaf6_checked
  · subst hl; exact silentTree13_leaf7_checked
  · subst hl; exact silentTree13_leaf8_checked
  · subst hl; exact silentTree13_leaf9_checked
  · subst hl; exact silentTree13_leaf10_checked
  · subst hl; exact silentTree13_leaf11_checked
  · subst hl; exact silentTree13_leaf12_checked
  · subst hl; exact silentTree13_leaf13_checked
  · subst hl; exact silentTree13_leaf14_checked
  · subst hl; exact silentTree13_leaf15_checked
  · subst hl; exact silentTree13_leaf16_checked
  · subst hl; exact silentTree13_leaf17_checked

end Erdos151
