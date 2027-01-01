import MathProofs.Erdos151.RamseySilentTree10d
import MathProofs.Erdos151.RamseySilentTree10p0
import MathProofs.Erdos151.RamseySilentTree10p1
import MathProofs.Erdos151.RamseySilentTree10p2

/-! The tree of cases of configuration 10, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 10. -/
def silentTree10 : Tree 14 :=
  (.alt 0 12 ([0, 3, 5, 12] : List (Fin 14))
    (.alt 0 7 ([0, 1, 5, 7] : List (Fin 14))
      (.alt 0 8 ([0, 1, 6, 8] : List (Fin 14))
        (.alt 0 9 ([0, 2, 4, 9] : List (Fin 14))
          (.alt 0 11 ([0, 3, 4, 11] : List (Fin 14))
            (.leaf silentTree10_leaf0)
            (.leaf silentTree10_leaf1)
          )
          (.leaf silentTree10_leaf2)
        )
        (.leaf silentTree10_leaf3)
      )
      (.alt 0 8 ([0, 1, 6, 8] : List (Fin 14))
        (.leaf silentTree10_leaf4)
        (.leaf silentTree10_leaf5)
      )
    )
    (.leaf silentTree10_leaf6)
  )

/-- Every alternative names the blank and a double of configuration 10. -/
theorem silentTree10_well : silentTree10.wellFormed silentConfig10 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 10 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree10_leaves :
    ∀ l ∈ Tree.leaves silentConfig10 [] silentTree10, Leaf.check silentConfig10 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree10, List.mem_append, List.mem_singleton] at hl
  rcases hl with (((((hl | hl) | hl) | hl) | (hl | hl)) | hl)
  · subst hl; exact silentTree10_leaf0_checked
  · subst hl; exact silentTree10_leaf1_checked
  · subst hl; exact silentTree10_leaf2_checked
  · subst hl; exact silentTree10_leaf3_checked
  · subst hl; exact silentTree10_leaf4_checked
  · subst hl; exact silentTree10_leaf5_checked
  · subst hl; exact silentTree10_leaf6_checked

end Erdos151
