import MathProofs.Erdos151.RamseySilentTree00d
import MathProofs.Erdos151.RamseySilentTree00p0

/-! The tree of cases of configuration 0, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 0. -/
def silentTree00 : Tree 14 :=
  (.alt 0 7 ([0, 1, 2, 7] : List (Fin 14))
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 14))
      (.alt 0 9 ([0, 2, 6, 9] : List (Fin 14))
        (.leaf silentTree00_leaf0)
        (.leaf silentTree00_leaf1)
      )
      (.leaf silentTree00_leaf2)
    )
    (.leaf silentTree00_leaf3)
  )

/-- Every alternative names the blank and a double of configuration 0. -/
theorem silentTree00_well : silentTree00.wellFormed silentConfig00 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 0 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree00_leaves :
    ∀ l ∈ Tree.leaves silentConfig00 [] silentTree00, Leaf.check silentConfig00 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree00, List.mem_append, List.mem_singleton] at hl
  rcases hl with (((hl | hl) | hl) | hl)
  · subst hl; exact silentTree00_leaf0_checked
  · subst hl; exact silentTree00_leaf1_checked
  · subst hl; exact silentTree00_leaf2_checked
  · subst hl; exact silentTree00_leaf3_checked

end Erdos151
