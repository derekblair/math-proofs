import URMFrameRaw
import URMTableChildRewind

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits KeyBits.Canon
variable {b : ℕ} {α : Type}

structure Pass (α : Type) where
  value : α
  slots : List Bool
  tape : List Bool
  rest : List Bool
  cost : ℕ

/-- One marked pass. A caller may consume each deposited key.
The other copy supplies the opposite stack, including the tags.
Only the added charges are accumulated here. -/
def turn (step : List Bool → α → α) :
    List Bool → List Bool → List Bool → α → ℕ → Pass α
  | bs, [], dst, a, p => ⟨a,bs,dst,[],p⟩
  | bs, false::xs, dst, a, p => ⟨a,bs,dst,xs,p⟩
  | bs, true::xs, dst, a, p =>
    let y := invoke bs xs
    let z := y.2
    turn step y.1 z.rest (emit dst (true::z.copy)).1 (step z.key a) (p+z.cost)
termination_by _ xs _ _ _ => xs.length
decreasing_by exact invoke_shorter bs xs

theorem turn_eq (step : List Bool → α → α) (us : List (Program.State b))
    (good : ∀ u ∈ us, Good u) (vs : List (Program.State b)) (tail s : List Bool)
    (a : α) (p : ℕ) :
    turn step (marks b) (TableTape.pack us ++ tail) (TableTape.pack vs ++ s) a p =
      ⟨us.reverse.foldr (fun u => step (encodeKey u)) a,marks b,
        TableTape.pack (us.reverse ++ vs) ++ s,tail,p+rawCost us⟩ := by
  induction us generalizing vs a p with
  | nil => simp only [TableTape.pack,List.cons_append,turn,List.reverse_nil,List.foldr_nil,
      List.nil_append,rawCost,List.map_nil,List.sum_nil,add_zero]
  | cons u us ih =>
    have head := Child.label_good u (good u (by simp))
    have rest : ∀ v ∈ us, Good v := fun v hv => good v (List.mem_cons_of_mem _ hv)
    have out : (emit (TableTape.pack vs ++ s) (true::encodeKey u)).1 =
        TableTape.pack (u::vs) ++ s := by
      simp only [emit_spec,TableTape.pack,List.cons_append,List.append_assoc]
    rw [TableTape.pack,List.cons_append,List.append_assoc,turn,invoke_key u head]
    simp only [out,ih rest,List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,
      List.append_assoc,List.singleton_append,rawCost,List.map_cons,List.sum_cons,add_assoc]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.turn_eq
