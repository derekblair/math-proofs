import Haar319FirstRowConcrete

namespace Haar319Matrix

def primaryEntry (u : genGroup) : F251 := asMatrix u 0 1

theorem primaryEntry_zero : primaryEntry (port 0) = 0 := by
  change (1 : Sq 7 F251) 0 1 = 0
  simp

theorem primaryEntry_one : primaryEntry (port 1) = 1 := by
  unfold primaryEntry
  rw [asMatrix_port_ne_zero _ (by decide)]
  simp [bidiag,chosenWeights,weightsA]

theorem primaryEntry_two : primaryEntry (port 2) = 3 := by
  unfold primaryEntry
  rw [asMatrix_port_ne_zero _ (by decide)]
  simp [bidiag,chosenWeights,weightsB]

set_option linter.unusedSimpArgs false in
theorem port_injective : Function.Injective port := by
  intro i j he
  have hv := congrArg primaryEntry he
  fin_cases i <;> fin_cases j <;>
    first | rfl | (change primaryEntry (port _) = primaryEntry (port _) at hv
                   simp only [primaryEntry_zero,primaryEntry_one,primaryEntry_two] at hv;
                   exfalso;
                   first
                   | exact (show (0 : F251) ≠ 1 by decide +kernel) hv
                   | exact (show (0 : F251) ≠ 3 by decide +kernel) hv
                   | exact (show (1 : F251) ≠ 0 by decide +kernel) hv
                   | exact (show (1 : F251) ≠ 3 by decide +kernel) hv
                   | exact (show (3 : F251) ≠ 0 by decide +kernel) hv
                   | exact (show (3 : F251) ≠ 1 by decide +kernel) hv)

def localNeighbor (s : Bool × genGroup) (c : Fin 3) : Bool × genGroup :=
  (!s.1, realMove s.1 s.2 c)

theorem localNeighbor_injective (s : Bool × genGroup) :
    Function.Injective (localNeighbor s) := by
  intro i j he
  have hs := congrArg Prod.snd he
  cases hp : s.1 with
  | false =>
    have h : s.2 * (port i)⁻¹ = s.2 * (port j)⁻¹ := by
      simpa [localNeighbor,realMove,hp] using hs
    exact port_injective (inv_injective (mul_left_cancel h))
  | true =>
    have h : s.2 * port i = s.2 * port j := by
      simpa [localNeighbor,realMove,hp] using hs
    exact port_injective (mul_left_cancel h)

def concreteNeighbors (s : Bool × genGroup) :=
  {x : Bool × genGroup // ∃ c, localNeighbor s c = x}

noncomputable def concreteNeighborEquiv (s : Bool × genGroup) : Fin 3 ≃ concreteNeighbors s :=
  Equiv.ofBijective (fun c => ⟨localNeighbor s c, ⟨c, rfl⟩⟩)
    ⟨fun _ _ h => localNeighbor_injective s (congrArg Subtype.val h),
      fun ⟨_, c, h⟩ => ⟨c, Subtype.ext h⟩⟩

#print axioms port_injective
#print axioms concreteNeighborEquiv
end Haar319Matrix
