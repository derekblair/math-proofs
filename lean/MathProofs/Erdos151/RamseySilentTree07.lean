import MathProofs.Erdos151.RamseySilentTree07d
import MathProofs.Erdos151.RamseySilentTree07p0

/-! The tree of cases of configuration 7, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 7. -/
def silentTree07 : Tree 10 :=
  (.leaf silentTree07_leaf0)

/-- Every alternative names the blank and a double of configuration 7. -/
theorem silentTree07_well : silentTree07.wellFormed silentConfig07 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 7 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree07_leaves :
    ∀ l ∈ Tree.leaves silentConfig07 [] silentTree07, Leaf.check silentConfig07 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree07, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl
  · subst hl; exact silentTree07_leaf0_checked

end Erdos151
