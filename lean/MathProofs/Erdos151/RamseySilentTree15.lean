import MathProofs.Erdos151.RamseySilentTree15d
import MathProofs.Erdos151.RamseySilentTree15p0
import MathProofs.Erdos151.RamseySilentTree15p1
import MathProofs.Erdos151.RamseySilentTree15p2
import MathProofs.Erdos151.RamseySilentTree15p3
import MathProofs.Erdos151.RamseySilentTree15p4
import MathProofs.Erdos151.RamseySilentTree15p5
import MathProofs.Erdos151.RamseySilentTree15p6

/-! The tree of cases of configuration 15, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 15. -/
def silentTree15 : Tree 15 :=
  (.alt 0 7 ([0, 1, 5, 7] : List (Fin 15))
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 15))
      (.alt 0 9 ([0, 2, 3, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.alt 0 11 ([0, 3, 5, 11] : List (Fin 15))
            (.alt 0 12 ([0, 3, 6, 12] : List (Fin 15))
              (.alt 0 13 ([0, 4, 5, 13] : List (Fin 15))
                (.alt 0 14 ([0, 4, 6, 14] : List (Fin 15))
                  (.split 6 11 0
                    (.split 6 13 0
                      (.leaf silentTree15_leaf0)
                      (.leaf silentTree15_leaf1)
                    )
                    (.leaf silentTree15_leaf2)
                  )
                  (.leaf silentTree15_leaf3)
                )
                (.leaf silentTree15_leaf4)
              )
              (.alt 0 13 ([0, 4, 5, 13] : List (Fin 15))
                (.leaf silentTree15_leaf5)
                (.leaf silentTree15_leaf6)
              )
            )
            (.alt 0 12 ([0, 3, 6, 12] : List (Fin 15))
              (.alt 0 14 ([0, 4, 6, 14] : List (Fin 15))
                (.leaf silentTree15_leaf7)
                (.leaf silentTree15_leaf8)
              )
              (.leaf silentTree15_leaf9)
            )
          )
          (.leaf silentTree15_leaf10)
        )
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.leaf silentTree15_leaf11)
          (.leaf silentTree15_leaf12)
        )
      )
      (.alt 0 9 ([0, 2, 3, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.leaf silentTree15_leaf13)
          (.leaf silentTree15_leaf14)
        )
        (.leaf silentTree15_leaf15)
      )
    )
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 15))
      (.alt 0 9 ([0, 2, 3, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 4, 10] : List (Fin 15))
          (.leaf silentTree15_leaf16)
          (.leaf silentTree15_leaf17)
        )
        (.leaf silentTree15_leaf18)
      )
      (.leaf silentTree15_leaf19)
    )
  )

/-- Every alternative names the blank and a double of configuration 15. -/
theorem silentTree15_well : silentTree15.wellFormed silentConfig15 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 15 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree15_leaves :
    ∀ l ∈ Tree.leaves silentConfig15 [] silentTree15, Leaf.check silentConfig15 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree15, List.mem_append, List.mem_singleton] at hl
  rcases hl with ((((((((((hl | hl) | hl) | hl) | hl) | (hl | hl)) | ((hl | hl) | hl)) | hl) | (hl | hl)) | ((hl | hl) | hl)) | (((hl | hl) | hl) | hl))
  · subst hl; exact silentTree15_leaf0_checked
  · subst hl; exact silentTree15_leaf1_checked
  · subst hl; exact silentTree15_leaf2_checked
  · subst hl; exact silentTree15_leaf3_checked
  · subst hl; exact silentTree15_leaf4_checked
  · subst hl; exact silentTree15_leaf5_checked
  · subst hl; exact silentTree15_leaf6_checked
  · subst hl; exact silentTree15_leaf7_checked
  · subst hl; exact silentTree15_leaf8_checked
  · subst hl; exact silentTree15_leaf9_checked
  · subst hl; exact silentTree15_leaf10_checked
  · subst hl; exact silentTree15_leaf11_checked
  · subst hl; exact silentTree15_leaf12_checked
  · subst hl; exact silentTree15_leaf13_checked
  · subst hl; exact silentTree15_leaf14_checked
  · subst hl; exact silentTree15_leaf15_checked
  · subst hl; exact silentTree15_leaf16_checked
  · subst hl; exact silentTree15_leaf17_checked
  · subst hl; exact silentTree15_leaf18_checked
  · subst hl; exact silentTree15_leaf19_checked

end Erdos151
