import MathProofs.Erdos151.RamseySilentTree12d
import MathProofs.Erdos151.RamseySilentTree12p0

/-! The tree of cases of configuration 12, assembled from its checked leaves. -/

namespace Erdos151

/-- The tree of cases of configuration 12. -/
def silentTree12 : Tree 13 :=
  (.alt 0 7 ([0, 1, 6, 7] : List (Fin 13))
    (.leaf silentTree12_leaf0)
    (.leaf silentTree12_leaf1)
  )

/-- Every alternative names the blank and a double of configuration 12. -/
theorem silentTree12_well : silentTree12.wellFormed silentConfig12 = true := by
  decide +kernel

set_option linter.unusedSimpArgs false in
/-- Every leaf of the tree of configuration 12 is checked. The unused
argument linter is off: whether `simp` uses `List.mem_singleton` here
varies between runs. -/
theorem silentTree12_leaves :
    ∀ l ∈ Tree.leaves silentConfig12 [] silentTree12, Leaf.check silentConfig12 l.1 l.2 = true := by
  intro l hl
  simp only [Tree.leaves, silentTree12, List.mem_append, List.mem_singleton] at hl
  rcases hl with (hl | hl)
  · subst hl; exact silentTree12_leaf0_checked
  · subst hl; exact silentTree12_leaf1_checked

end Erdos151
