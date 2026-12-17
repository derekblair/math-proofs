import MathProofs.Erdos151.RamseyClassRows
import MathProofs.Erdos151.RamseySilentTree00
import MathProofs.Erdos151.RamseySilentTree01
import MathProofs.Erdos151.RamseySilentTree02
import MathProofs.Erdos151.RamseySilentTree03
import MathProofs.Erdos151.RamseySilentTree04
import MathProofs.Erdos151.RamseySilentTree05
import MathProofs.Erdos151.RamseySilentTree06
import MathProofs.Erdos151.RamseySilentTree07
import MathProofs.Erdos151.RamseySilentTree08
import MathProofs.Erdos151.RamseySilentTree09
import MathProofs.Erdos151.RamseySilentTree10
import MathProofs.Erdos151.RamseySilentTree11
import MathProofs.Erdos151.RamseySilentTree12
import MathProofs.Erdos151.RamseySilentTree13
import MathProofs.Erdos151.RamseySilentTree14
import MathProofs.Erdos151.RamseySilentTree15
import MathProofs.Erdos151.RamseySilentTree16
import MathProofs.Erdos151.RamseySilentTree17
import MathProofs.Erdos151.RamseySilentTree18
import MathProofs.Erdos151.RamseySilentTree19
import MathProofs.Erdos151.RamseySilentTree20

/-! The 21 configurations of double labels at (6, 20, 36) with 132 edges,
each with its tree of cases. Every leaf of every tree is checked by the
kernel, piece by piece, in the modules of its configuration. -/

namespace Erdos151

/-- The 21 representatives, in the order of the independent check. -/
def silentConfigOf : Fin 21 → Config :=
  ![silentConfig00, silentConfig01, silentConfig02, silentConfig03, silentConfig04, silentConfig05, silentConfig06, silentConfig07, silentConfig08, silentConfig09, silentConfig10, silentConfig11, silentConfig12, silentConfig13, silentConfig14, silentConfig15, silentConfig16, silentConfig17, silentConfig18, silentConfig19, silentConfig20]

/-- Every tree is well formed and every leaf of every tree is checked. -/
theorem silentTrees_checked (i : Fin 21) :
    ∃ t : Tree (silentConfigOf i).n, t.wellFormed (silentConfigOf i) = true ∧
      ∀ l ∈ Tree.leaves (silentConfigOf i) [] t, Leaf.check (silentConfigOf i) l.1 l.2 = true := by
  fin_cases i
  · exact ⟨silentTree00, silentTree00_well, silentTree00_leaves⟩
  · exact ⟨silentTree01, silentTree01_well, silentTree01_leaves⟩
  · exact ⟨silentTree02, silentTree02_well, silentTree02_leaves⟩
  · exact ⟨silentTree03, silentTree03_well, silentTree03_leaves⟩
  · exact ⟨silentTree04, silentTree04_well, silentTree04_leaves⟩
  · exact ⟨silentTree05, silentTree05_well, silentTree05_leaves⟩
  · exact ⟨silentTree06, silentTree06_well, silentTree06_leaves⟩
  · exact ⟨silentTree07, silentTree07_well, silentTree07_leaves⟩
  · exact ⟨silentTree08, silentTree08_well, silentTree08_leaves⟩
  · exact ⟨silentTree09, silentTree09_well, silentTree09_leaves⟩
  · exact ⟨silentTree10, silentTree10_well, silentTree10_leaves⟩
  · exact ⟨silentTree11, silentTree11_well, silentTree11_leaves⟩
  · exact ⟨silentTree12, silentTree12_well, silentTree12_leaves⟩
  · exact ⟨silentTree13, silentTree13_well, silentTree13_leaves⟩
  · exact ⟨silentTree14, silentTree14_well, silentTree14_leaves⟩
  · exact ⟨silentTree15, silentTree15_well, silentTree15_leaves⟩
  · exact ⟨silentTree16, silentTree16_well, silentTree16_leaves⟩
  · exact ⟨silentTree17, silentTree17_well, silentTree17_leaves⟩
  · exact ⟨silentTree18, silentTree18_well, silentTree18_leaves⟩
  · exact ⟨silentTree19, silentTree19_well, silentTree19_leaves⟩
  · exact ⟨silentTree20, silentTree20_well, silentTree20_leaves⟩

end Erdos151
