import MathProofs.Erdos151.RamseySilentTree20d
import MathProofs.Erdos151.RamseySilentTree20p0

/-! The tree of cases of configuration 20, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 20. -/
def silentTree20 : Tree 12 :=
  (.alt 0 7 ([0, 1, 6, 7] : List (Fin 12))
    (.alt 0 8 ([0, 2, 5, 8] : List (Fin 12))
      (.alt 0 10 ([0, 3, 6, 10] : List (Fin 12))
        (.leaf silentTree20_leaf0)
        (.leaf silentTree20_leaf1)
      )
      (.leaf silentTree20_leaf2)
    )
    (.leaf silentTree20_leaf3)
  )

/-- Every alternative names the blank and a double of configuration 20. -/
theorem silentTree20_well : silentTree20.wellFormed silentConfig20 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 20 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree20_leaves :
    ∀ l ∈ Tree.leaves silentConfig20 [] silentTree20, Leaf.check silentConfig20 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree20, List.mem_append, List.mem_singleton] at hl
  rcases hl with (((hl | hl) | hl) | hl)
  · subst hl; exact silentTree20_leaf0_checked
  · subst hl; exact silentTree20_leaf1_checked
  · subst hl; exact silentTree20_leaf2_checked
  · subst hl; exact silentTree20_leaf3_checked

end Erdos151
