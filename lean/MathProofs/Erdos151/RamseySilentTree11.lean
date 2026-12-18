import MathProofs.Erdos151.RamseySilentTree11d
import MathProofs.Erdos151.RamseySilentTree11p0
import MathProofs.Erdos151.RamseySilentTree11p1
import MathProofs.Erdos151.RamseySilentTree11p2
import MathProofs.Erdos151.RamseySilentTree11p3
import MathProofs.Erdos151.RamseySilentTree11p4
import MathProofs.Erdos151.RamseySilentTree11p5

/-! The tree of cases of configuration 11, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 11. -/
def silentTree11 : Tree 15 :=
  (.alt 0 7 ([0, 1, 5, 7] : List (Fin 15))
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 15))
      (.alt 0 9 ([0, 2, 4, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 6, 10] : List (Fin 15))
          (.alt 0 14 ([0, 4, 5, 14] : List (Fin 15))
            (.alt 0 11 ([0, 3, 4, 11] : List (Fin 15))
              (.alt 0 13 ([0, 3, 6, 13] : List (Fin 15))
                (.alt 0 12 ([0, 3, 5, 12] : List (Fin 15))
                  (.leaf silentTree11_leaf0)
                  (.leaf silentTree11_leaf1)
                )
                (.leaf silentTree11_leaf2)
              )
              (.alt 0 12 ([0, 3, 5, 12] : List (Fin 15))
                (.alt 0 13 ([0, 3, 6, 13] : List (Fin 15))
                  (.leaf silentTree11_leaf3)
                  (.leaf silentTree11_leaf4)
                )
                (.leaf silentTree11_leaf5)
              )
            )
            (.leaf silentTree11_leaf6)
          )
          (.leaf silentTree11_leaf7)
        )
        (.alt 0 10 ([0, 2, 6, 10] : List (Fin 15))
          (.alt 0 11 ([0, 3, 4, 11] : List (Fin 15))
            (.leaf silentTree11_leaf8)
            (.leaf silentTree11_leaf9)
          )
          (.leaf silentTree11_leaf10)
        )
      )
      (.alt 0 9 ([0, 2, 4, 9] : List (Fin 15))
        (.alt 0 10 ([0, 2, 6, 10] : List (Fin 15))
          (.leaf silentTree11_leaf11)
          (.leaf silentTree11_leaf12)
        )
        (.leaf silentTree11_leaf13)
      )
    )
    (.alt 0 12 ([0, 3, 5, 12] : List (Fin 15))
      (.alt 0 8 ([0, 1, 6, 8] : List (Fin 15))
        (.alt 0 9 ([0, 2, 4, 9] : List (Fin 15))
          (.alt 0 10 ([0, 2, 6, 10] : List (Fin 15))
            (.leaf silentTree11_leaf14)
            (.leaf silentTree11_leaf15)
          )
          (.leaf silentTree11_leaf16)
        )
        (.leaf silentTree11_leaf17)
      )
      (.leaf silentTree11_leaf18)
    )
  )

/-- Every alternative names the blank and a double of configuration 11. -/
theorem silentTree11_well : silentTree11.wellFormed silentConfig11 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 11 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree11_leaves :
    ∀ l ∈ Tree.leaves silentConfig11 [] silentTree11, Leaf.check silentConfig11 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree11, List.mem_append, List.mem_singleton] at hl
  rcases hl with ((((((((hl | hl) | hl) | ((hl | hl) | hl)) | hl) | hl) | ((hl | hl) | hl)) | ((hl | hl) | hl)) | ((((hl | hl) | hl) | hl) | hl))
  · subst hl; exact silentTree11_leaf0_checked
  · subst hl; exact silentTree11_leaf1_checked
  · subst hl; exact silentTree11_leaf2_checked
  · subst hl; exact silentTree11_leaf3_checked
  · subst hl; exact silentTree11_leaf4_checked
  · subst hl; exact silentTree11_leaf5_checked
  · subst hl; exact silentTree11_leaf6_checked
  · subst hl; exact silentTree11_leaf7_checked
  · subst hl; exact silentTree11_leaf8_checked
  · subst hl; exact silentTree11_leaf9_checked
  · subst hl; exact silentTree11_leaf10_checked
  · subst hl; exact silentTree11_leaf11_checked
  · subst hl; exact silentTree11_leaf12_checked
  · subst hl; exact silentTree11_leaf13_checked
  · subst hl; exact silentTree11_leaf14_checked
  · subst hl; exact silentTree11_leaf15_checked
  · subst hl; exact silentTree11_leaf16_checked
  · subst hl; exact silentTree11_leaf17_checked
  · subst hl; exact silentTree11_leaf18_checked

end Erdos151
