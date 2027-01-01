import MathProofs.Erdos151.RamseySilentTree18d
import MathProofs.Erdos151.RamseySilentTree18p0

/-! The tree of cases of configuration 18, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 18. -/
def silentTree18 : Tree 13 :=
  (.alt 0 7 ([0, 1, 6, 7] : List (Fin 13))
    (.alt 0 8 ([0, 2, 4, 8] : List (Fin 13))
      (.alt 0 9 ([0, 2, 5, 9] : List (Fin 13))
        (.leaf silentTree18_leaf0)
        (.leaf silentTree18_leaf1)
      )
      (.leaf silentTree18_leaf2)
    )
    (.leaf silentTree18_leaf3)
  )

/-- Every alternative names the blank and a double of configuration 18. -/
theorem silentTree18_well : silentTree18.wellFormed silentConfig18 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 18 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree18_leaves :
    ∀ l ∈ Tree.leaves silentConfig18 [] silentTree18, Leaf.check silentConfig18 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree18, List.mem_append, List.mem_singleton] at hl
  rcases hl with (((hl | hl) | hl) | hl)
  · subst hl; exact silentTree18_leaf0_checked
  · subst hl; exact silentTree18_leaf1_checked
  · subst hl; exact silentTree18_leaf2_checked
  · subst hl; exact silentTree18_leaf3_checked

end Erdos151
