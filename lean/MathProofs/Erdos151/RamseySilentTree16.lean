import MathProofs.Erdos151.RamseySilentTree16d
import MathProofs.Erdos151.RamseySilentTree16p0

/-! The tree of cases of configuration 16, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 16. -/
def silentTree16 : Tree 13 :=
  (.alt 0 7 ([0, 1, 5, 7] : List (Fin 13))
    (.alt 0 8 ([0, 1, 6, 8] : List (Fin 13))
      (.leaf silentTree16_leaf0)
      (.leaf silentTree16_leaf1)
    )
    (.leaf silentTree16_leaf2)
  )

/-- Every alternative names the blank and a double of configuration 16. -/
theorem silentTree16_well : silentTree16.wellFormed silentConfig16 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 16 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree16_leaves :
    ∀ l ∈ Tree.leaves silentConfig16 [] silentTree16, Leaf.check silentConfig16 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree16, List.mem_append, List.mem_singleton] at hl
  rcases hl with ((hl | hl) | hl)
  · subst hl; exact silentTree16_leaf0_checked
  · subst hl; exact silentTree16_leaf1_checked
  · subst hl; exact silentTree16_leaf2_checked

end Erdos151
