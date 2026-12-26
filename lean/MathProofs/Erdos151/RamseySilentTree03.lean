import MathProofs.Erdos151.RamseySilentTree03d
import MathProofs.Erdos151.RamseySilentTree03p0
import MathProofs.Erdos151.RamseySilentTree03p1
import MathProofs.Erdos151.RamseySilentTree03p2
import MathProofs.Erdos151.RamseySilentTree03p3
import MathProofs.Erdos151.RamseySilentTree03p4

/-! The tree of cases of configuration 3, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 3. -/
def silentTree03 : Tree 15 :=
  (.alt 0 7 ([0, 1, 2, 7] : List (Fin 15))
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 15))
      (.alt 0 9 ([0, 2, 5, 9] : List (Fin 15))
        (.alt 0 10 ([0, 3, 4, 10] : List (Fin 15))
          (.alt 0 11 ([0, 3, 5, 11] : List (Fin 15))
            (.alt 0 13 ([0, 4, 5, 13] : List (Fin 15))
              (.alt 0 12 ([0, 3, 6, 12] : List (Fin 15))
                (.leaf silentTree03_leaf0)
                (.leaf silentTree03_leaf1)
              )
              (.leaf silentTree03_leaf2)
            )
            (.alt 0 13 ([0, 4, 5, 13] : List (Fin 15))
              (.leaf silentTree03_leaf3)
              (.leaf silentTree03_leaf4)
            )
          )
          (.alt 0 11 ([0, 3, 5, 11] : List (Fin 15))
            (.alt 0 12 ([0, 3, 6, 12] : List (Fin 15))
              (.leaf silentTree03_leaf5)
              (.leaf silentTree03_leaf6)
            )
            (.leaf silentTree03_leaf7)
          )
        )
        (.leaf silentTree03_leaf8)
      )
      (.alt 0 9 ([0, 2, 5, 9] : List (Fin 15))
        (.leaf silentTree03_leaf9)
        (.leaf silentTree03_leaf10)
      )
    )
    (.leaf silentTree03_leaf11)
  )

/-- Every alternative names the blank and a double of configuration 3. -/
theorem silentTree03_well : silentTree03.wellFormed silentConfig03 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 3 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree03_leaves :
    ∀ l ∈ Tree.leaves silentConfig03 [] silentTree03, Leaf.check silentConfig03 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree03, List.mem_append, List.mem_singleton] at hl
  rcases hl with (((((((hl | hl) | hl) | (hl | hl)) | ((hl | hl) | hl)) | hl) | (hl | hl)) | hl)
  · subst hl; exact silentTree03_leaf0_checked
  · subst hl; exact silentTree03_leaf1_checked
  · subst hl; exact silentTree03_leaf2_checked
  · subst hl; exact silentTree03_leaf3_checked
  · subst hl; exact silentTree03_leaf4_checked
  · subst hl; exact silentTree03_leaf5_checked
  · subst hl; exact silentTree03_leaf6_checked
  · subst hl; exact silentTree03_leaf7_checked
  · subst hl; exact silentTree03_leaf8_checked
  · subst hl; exact silentTree03_leaf9_checked
  · subst hl; exact silentTree03_leaf10_checked
  · subst hl; exact silentTree03_leaf11_checked

end Erdos151
