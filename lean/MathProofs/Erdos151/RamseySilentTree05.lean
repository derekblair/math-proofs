import MathProofs.Erdos151.RamseySilentTree05d
import MathProofs.Erdos151.RamseySilentTree05p0

/-! The tree of cases of configuration 5, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 5. -/
def silentTree05 : Tree 14 :=
  (.leaf silentTree05_leaf0)

/-- Every alternative names the blank and a double of configuration 5. -/
theorem silentTree05_well : silentTree05.wellFormed silentConfig05 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 5 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree05_leaves :
    ∀ l ∈ Tree.leaves silentConfig05 [] silentTree05, Leaf.check silentConfig05 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree05, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl
  · subst hl; exact silentTree05_leaf0_checked

end Erdos151
