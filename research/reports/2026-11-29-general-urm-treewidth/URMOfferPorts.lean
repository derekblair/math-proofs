import URMOfferPacket
import URMCodeSides

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
variable {α : Type} {b q : ℕ}

theorem ofSum (f : Fin (b+q) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin b => f (finSumFinEquiv (Sum.inl i))) ++
      List.ofFn (fun i : Fin q => f (finSumFinEquiv (Sum.inr i))) :=
  List.ofFn_add (f := f)

theorem positionMap (f : Token b q → α) :
    (positions b q).map f =
      List.ofFn (fun i : Fin b => f (.inl i)) ++ List.ofFn (fun i : Fin q => f (.inr i)) := by
  rw [positions,List.map_ofFn,ofSum]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem full_eq {d : ℕ} (z : Fin (b+q) → Bus d) :
    (positions b q).map (fun i => List.ofFn (z (finSumFinEquiv i))) =
      (List.ofFn z).map List.ofFn := by
  simp only [positions,List.map_ofFn,Function.comp_def,Equiv.apply_symm_apply]

/-- The new pin is first after the bag. Its word goes to density
only. The unused right output consists of the bag copies. -/
theorem unary_eq (b m d : ℕ) (z : Fin (b+(m+1)) → Bus d) :
    route b 1 m 0 d (flat z) =
      ⟨(positions b (m+1)).map (fun i => List.ofFn (z (finSumFinEquiv i))),
        (positions b m).map (fun i => List.ofFn (sideWords ((insertion m).symm ∘ some) z i)),
        List.ofFn (fun i : Fin b => List.ofFn (z (finSumFinEquiv (Sum.inl i)))),
        [],fee (b+(m+1)) d⟩ := by
  let a := List.ofFn (fun i : Fin b => z (finSumFinEquiv (Sum.inl i)))
  let v := fun i : Fin (m+1) => z (finSumFinEquiv (Sum.inr i))
  let x := List.ofFn (fun i : Fin m => v i.succ)
  have hz : List.ofFn z = a ++ ([v 0] ++ (x ++ [])) := by
    rw [ofSum,List.append_nil]
    change a ++ List.ofFn v = _
    rw [List.ofFn_succ (f := v)] <;> rfl
  refine (packet_eq z a [v 0] x [] List.length_ofFn rfl List.length_ofFn rfl hz).trans ?_
  rw [full_eq,positionMap]
  simp only [List.append_nil,List.map_append,a,x,List.map_ofFn] <;> rfl

/-- Both restrictions receive all bag slots, even disabled ones.
The left and right occurrence blocks are adjacent on the source. -/
theorem binary_eq (b m j d : ℕ) (z : Fin (b+(m+j)) → Bus d) :
    route b 0 m j d (flat z) =
      ⟨(positions b (m+j)).map (fun i => List.ofFn (z (finSumFinEquiv i))),
        (positions b m).map (fun i => List.ofFn (sideWords (finSumFinEquiv ∘ Sum.inl) z i)),
        (positions b j).map (fun i => List.ofFn (sideWords (finSumFinEquiv ∘ Sum.inr) z i)),
        [],fee (b+(m+j)) d⟩ := by
  let a := List.ofFn (fun i : Fin b => z (finSumFinEquiv (Sum.inl i)))
  let v := fun i : Fin (m+j) => z (finSumFinEquiv (Sum.inr i))
  let x := List.ofFn (fun i : Fin m => v (finSumFinEquiv (Sum.inl i)))
  let y := List.ofFn (fun i : Fin j => v (finSumFinEquiv (Sum.inr i)))
  have hz : List.ofFn z = a ++ ([] ++ (x ++ y)) := by
    rw [ofSum]
    exact congrArg (fun t => a ++ t) (ofSum v)
  refine (packet_eq z a [] x y List.length_ofFn rfl List.length_ofFn List.length_ofFn hz).trans ?_
  rw [full_eq,positionMap,positionMap]
  simp only [List.map_append,a,x,y,List.map_ofFn] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.ofSum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.positionMap
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.full_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.unary_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Roster.Offer.binary_eq
