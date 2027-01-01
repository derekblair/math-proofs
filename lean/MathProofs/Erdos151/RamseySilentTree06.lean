import MathProofs.Erdos151.RamseySilentTree06d
import MathProofs.Erdos151.RamseySilentTree06p0

/-! The tree of cases of configuration 6, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 6. -/
def silentTree06 : Tree 12 :=
  (.leaf silentTree06_leaf0)

/-- Every alternative names the blank and a double of configuration 6. -/
theorem silentTree06_well : silentTree06.wellFormed silentConfig06 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 6 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree06_leaves :
    ∀ l ∈ Tree.leaves silentConfig06 [] silentTree06, Leaf.check silentConfig06 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree06, List.mem_append, List.mem_singleton] at hl
  rcases hl with hl
  · subst hl; exact silentTree06_leaf0_checked

end Erdos151
