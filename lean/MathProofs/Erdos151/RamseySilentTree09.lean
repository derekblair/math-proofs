import MathProofs.Erdos151.RamseySilentTree09d
import MathProofs.Erdos151.RamseySilentTree09p0
import MathProofs.Erdos151.RamseySilentTree09p1
import MathProofs.Erdos151.RamseySilentTree09p2

/-! The tree of cases of configuration 9, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 9. -/
def silentTree09 : Tree 14 :=
  (.alt 0 11 ([0, 3, 4, 11] : List (Fin 14))
    (.alt 0 7 ([0, 1, 5, 7] : List (Fin 14))
      (.alt 0 8 ([0, 1, 6, 8] : List (Fin 14))
        (.alt 0 9 ([0, 2, 5, 9] : List (Fin 14))
          (.alt 0 10 ([0, 2, 6, 10] : List (Fin 14))
            (.alt 0 12 ([0, 3, 6, 12] : List (Fin 14))
              (.alt 0 13 ([0, 4, 5, 13] : List (Fin 14))
                (.leaf silentTree09_leaf0)
                (.leaf silentTree09_leaf1)
              )
              (.leaf silentTree09_leaf2)
            )
            (.leaf silentTree09_leaf3)
          )
          (.leaf silentTree09_leaf4)
        )
        (.alt 0 10 ([0, 2, 6, 10] : List (Fin 14))
          (.leaf silentTree09_leaf5)
          (.leaf silentTree09_leaf6)
        )
      )
      (.alt 0 9 ([0, 2, 5, 9] : List (Fin 14))
        (.alt 0 8 ([0, 1, 6, 8] : List (Fin 14))
          (.leaf silentTree09_leaf7)
          (.leaf silentTree09_leaf8)
        )
        (.leaf silentTree09_leaf9)
      )
    )
    (.leaf silentTree09_leaf10)
  )

/-- Every alternative names the blank and a double of configuration 9. -/
theorem silentTree09_well : silentTree09.wellFormed silentConfig09 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 9 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree09_leaves :
    ∀ l ∈ Tree.leaves silentConfig09 [] silentTree09, Leaf.check silentConfig09 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree09, List.mem_append, List.mem_singleton] at hl
  rcases hl with (((((((hl | hl) | hl) | hl) | hl) | (hl | hl)) | ((hl | hl) | hl)) | hl)
  · subst hl; exact silentTree09_leaf0_checked
  · subst hl; exact silentTree09_leaf1_checked
  · subst hl; exact silentTree09_leaf2_checked
  · subst hl; exact silentTree09_leaf3_checked
  · subst hl; exact silentTree09_leaf4_checked
  · subst hl; exact silentTree09_leaf5_checked
  · subst hl; exact silentTree09_leaf6_checked
  · subst hl; exact silentTree09_leaf7_checked
  · subst hl; exact silentTree09_leaf8_checked
  · subst hl; exact silentTree09_leaf9_checked
  · subst hl; exact silentTree09_leaf10_checked

end Erdos151
