import MathProofs.Erdos151.RamseySilentTree02d
import MathProofs.Erdos151.RamseySilentTree02p0

/-! The tree of cases of configuration 2, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 2. -/
def silentTree02 : Tree 12 :=
  (.leaf silentTree02_leaf0)

/-- Every alternative names the blank and a double of configuration 2. -/
theorem silentTree02_well : silentTree02.wellFormed silentConfig02 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 2 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree02_leaves :
    ∀ l ∈ Tree.leaves silentConfig02 [] silentTree02, Leaf.check silentConfig02 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree02, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl
  · subst hl; exact silentTree02_leaf0_checked

end Erdos151
