import URMReverseBankLoop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
open Dense
open Forest.Stream.Returns (Head)
variable {w n m g : ℕ}

/-- The suffix of the forward list is processed first. Both
free sides grow by exactly the bits of that suffix, while
the edge source is restored before every latch. -/
theorem fold_prefix (m g : ℕ) (xs : List (PairData (w+1) n))
    (es : List (Bus (w+1))) (t l s f u : List Bool) (fit : u.length ≤ (words es).length) :
    let e := Motion.fresh (words es).reverse
    fold w n m g ⟨(names xs).reverse ++ t,l⟩ ⟨(fields xs).reverse ++ s,f⟩
        e ⟨[],u⟩ (saved m g []) 0 0 =
      fold w n m g ⟨t,names xs ++ l⟩ ⟨s,fields xs ++ f⟩ e ⟨[],spent xs es u⟩
        (ins m g es xs) (xs.length*gateFee n m g es) (xs.length*readFee n es) := by
  induction xs generalizing t s with
  | nil => simp [names,words,fields,spent,ins,markRows]
  | cons x xs ih =>
    have a : names (x::xs) = List.ofFn x.tag ++ names xs := by
      simp only [names,words,List.map_cons,List.flatMap_cons]
    have b : fields (x::xs) = payload x ++ fields xs := by simp only [fields,List.flatMap_cons]
    dsimp only
    rw [a,b,List.reverse_append,List.reverse_append,List.append_assoc,List.append_assoc,ih]
    rw [fold_one x es t (names xs ++ l) s (fields xs ++ f) (spent xs es u) (spent_le xs es u fit)]
    simp only [List.append_assoc,
      ins_cons,List.length_cons,Nat.succ_mul,spent]

def price (n : ℕ) (es : List (Bus (w+1))) (H : ℕ) := H*readFee n es+1

theorem fold_eq (m g : ℕ) (xs : List (PairData (w+1) n)) (es : List (Bus (w+1))) :
    let e := Motion.fresh (words es).reverse
    fold w n m g (Motion.fresh (names xs).reverse) (Motion.fresh (fields xs).reverse)
        e (Motion.fresh []) (saved m g []) 0 0 =
      ⟨arrange m g es xs,⟨[],names xs⟩,⟨[],fields xs⟩,e,⟨[],spent xs es []⟩,price n es xs.length⟩ := by
  have h := fold_prefix m g xs es [] [] [] [] [] (Nat.zero_le _)
  simp only [List.append_nil,Motion.fresh] at h
  have bank : Output.mk (freeze (ins m g es xs)) (xs.length*gateFee n m g es) =
      arrange m g es xs := by
    have gates := arrange_gates m g es xs
    change (arrange m g es xs).gates = xs.length*gateFee n m g es at gates
    rw [← gates]
    rfl
  dsimp only [Motion.fresh]
  rw [h,fold,dif_pos rfl,bank]
  <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.fold_prefix
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.ReverseBank.fold_eq
