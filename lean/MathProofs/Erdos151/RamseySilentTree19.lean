import MathProofs.Erdos151.RamseySilentTree19d
import MathProofs.Erdos151.RamseySilentTree19p0

/-! The tree of cases of configuration 19, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 19. -/
def silentTree19 : Tree 11 :=
  (.leaf silentTree19_leaf0)

/-- Every alternative names the blank and a double of configuration 19. -/
theorem silentTree19_well : silentTree19.wellFormed silentConfig19 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 19 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree19_leaves :
    ∀ l ∈ Tree.leaves silentConfig19 [] silentTree19, Leaf.check silentConfig19 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree19, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl
  · subst hl; exact silentTree19_leaf0_checked

end Erdos151
