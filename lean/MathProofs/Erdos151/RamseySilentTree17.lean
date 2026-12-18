import MathProofs.Erdos151.RamseySilentTree17d
import MathProofs.Erdos151.RamseySilentTree17p0

/-! The tree of cases of configuration 17, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 17. -/
def silentTree17 : Tree 14 :=
  (.alt 0 7 ([0, 1, 6, 7] : List (Fin 14))
    (.alt 0 8 ([0, 2, 4, 8] : List (Fin 14))
      (.leaf silentTree17_leaf0)
      (.leaf silentTree17_leaf1)
    )
    (.leaf silentTree17_leaf2)
  )

/-- Every alternative names the blank and a double of configuration 17. -/
theorem silentTree17_well : silentTree17.wellFormed silentConfig17 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 17 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree17_leaves :
    ∀ l ∈ Tree.leaves silentConfig17 [] silentTree17, Leaf.check silentConfig17 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree17, List.mem_append, List.mem_singleton] at hl
  rcases hl with ((hl | hl) | hl)
  · subst hl; exact silentTree17_leaf0_checked
  · subst hl; exact silentTree17_leaf1_checked
  · subst hl; exact silentTree17_leaf2_checked

end Erdos151
