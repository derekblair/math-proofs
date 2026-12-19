import MathProofs.Erdos151.RamseySilentTree04d
import MathProofs.Erdos151.RamseySilentTree04p0

/-! The tree of cases of configuration 4, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 4. -/
def silentTree04 : Tree 13 :=
  (.alt 0 7 ([0, 1, 2, 7] : List (Fin 13))
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 13))
      (.alt 0 9 ([0, 2, 5, 9] : List (Fin 13))
        (.leaf silentTree04_leaf0)
        (.leaf silentTree04_leaf1)
      )
      (.leaf silentTree04_leaf2)
    )
    (.leaf silentTree04_leaf3)
  )

/-- Every alternative names the blank and a double of configuration 4. -/
theorem silentTree04_well : silentTree04.wellFormed silentConfig04 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 4 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree04_leaves :
    ∀ l ∈ Tree.leaves silentConfig04 [] silentTree04, Leaf.check silentConfig04 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree04, List.mem_append, List.mem_singleton] at hl
  rcases hl with (((hl | hl) | hl) | hl)
  · subst hl; exact silentTree04_leaf0_checked
  · subst hl; exact silentTree04_leaf1_checked
  · subst hl; exact silentTree04_leaf2_checked
  · subst hl; exact silentTree04_leaf3_checked

end Erdos151
