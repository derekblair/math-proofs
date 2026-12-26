import MathProofs.Erdos151.RamseySilentTree08d
import MathProofs.Erdos151.RamseySilentTree08p0

/-! The tree of cases of configuration 8, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 8. -/
def silentTree08 : Tree 13 :=
  (.leaf silentTree08_leaf0)

/-- Every alternative names the blank and a double of configuration 8. -/
theorem silentTree08_well : silentTree08.wellFormed silentConfig08 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 8 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree08_leaves :
    ∀ l ∈ Tree.leaves silentConfig08 [] silentTree08, Leaf.check silentConfig08 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree08, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl
  · subst hl; exact silentTree08_leaf0_checked

end Erdos151
