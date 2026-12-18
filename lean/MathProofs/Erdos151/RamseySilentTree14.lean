import MathProofs.Erdos151.RamseySilentTree14d
import MathProofs.Erdos151.RamseySilentTree14p0

/-! The tree of cases of configuration 14, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 14. -/
def silentTree14 : Tree 13 :=
  (.alt 0 7 ([0, 1, 5, 7] : List (Fin 13))
    (.leaf silentTree14_leaf0)
    (.leaf silentTree14_leaf1)
  )

/-- Every alternative names the blank and a double of configuration 14. -/
theorem silentTree14_well : silentTree14.wellFormed silentConfig14 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 14 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree14_leaves :
    ∀ l ∈ Tree.leaves silentConfig14 [] silentTree14, Leaf.check silentConfig14 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree14, List.mem_append, List.mem_singleton] at hl
  rcases hl with (hl | hl)
  · subst hl; exact silentTree14_leaf0_checked
  · subst hl; exact silentTree14_leaf1_checked

end Erdos151
