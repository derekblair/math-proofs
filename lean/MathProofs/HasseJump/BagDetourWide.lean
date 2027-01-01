import MathProofs.HasseJump.BagDetourCuts

/-! # Removing the geometric premises at a large path budget

With allowance for all n vertices, the original two terminals already
suffice. Restoring x lets the two links in the definition of minimality
meet at x, with no need to choose centers.
-/

namespace HasseJump.Frontier.Detour
open Finset

variable {n : ℕ} {G : Fin n → Fin n → Bool} {U S : Area n} {k h : ℕ}

theorem mem_cuts_wide (sym : ∀ u v, G u v = G v u) (m : Minimal G U S)
    (sz : S.card ≤ k) (wide : n ≤ 2*h-1) : S ∈ cuts G U k h := by
  obtain ⟨sub,a,ma,b,mb,diff,no,full⟩ := m
  have ua := (mem_sdiff.mp ma).1
  have ub := (mem_sdiff.mp mb).1
  refine mem_biUnion.mpr ⟨a,ua,mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨diff.symm,ub⟩,
    (mem_separators _ _ _ _ _ _).mpr ⟨sz,(prefix_separates ua ub).mpr no,?_⟩⟩⟩
  intro x mx
  obtain ⟨left,right⟩ := full x mx
  have inc : U \ S ⊆ U \ S.erase x := by
    intro y my
    obtain ⟨inU,out⟩ := mem_sdiff.mp my
    exact mem_sdiff.mpr ⟨inU,fun mem => out (mem_of_mem_erase mem)⟩
  have through : Link G (U \ S.erase x) a b :=
    (left.mono inc).trans ((right.flip sym).mono inc) (mem_sdiff.mpr ⟨sub mx,notMem_erase _ _⟩)
  by_contra missing
  refine (prefix_separates (G := G) (S := S.erase x) ua ub).mp ?_ through
  intro P ok
  have bound : P.card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ P
  by_contra miss
  exact missing ⟨P,ok,bound.trans wide,fun y my mem => miss ⟨y,my,mem⟩⟩

end HasseJump.Frontier.Detour
