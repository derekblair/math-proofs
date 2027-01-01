import URMFrameSupply
import URMTableWordSearch

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.TableTape KeyBits KeyBits.Canon URMChoice
variable {b : ℕ} {R : Type}

/-- Scan the actual readback. The comparison fold and final
restoration use the old tally. The added work is kept separately. -/
def compareRow (key : List Bool) (z : Read) (a : Tally (List Bool)) :=
  finishRecord a (z.rest,z.copy.foldl probeBit ⟨key,[],false,true::a.value,0⟩)

theorem compareRow_key (key : List Bool) (v : Program.State b) (tail : List Bool)
    (a : Tally (List Bool)) :
    compareRow key ⟨encodeKey v,encodeKey v,tail,payment v⟩ a =
      probeSpec key (encodeKey v) tail a := by
  rw [← probeRecord_key key v tail a,probeRecord,probeFrame_key]
  <;> rfl

/-- Only misses continue. The returned capacity, query and
unread suffix supply the next iteration. -/
structure Loop where
  slots : List Bool
  table : Tally (List Bool)
  cost : ℕ

def search : List Bool → List Bool → List Bool → Tally (List Bool) → Loop
  | bs, key, [], held => ⟨bs,putBack held (dropQuery key []),0⟩
  | bs, key, false::xs, held => ⟨bs,putBack held (installQuery key xs),0⟩
  | bs, key, true::xs, held =>
    let y := invoke bs xs
    let z := compareRow key y.2 held
    if z.hit then ⟨y.1,putBack z.held (dropQuery z.key z.rest),y.2.cost⟩
    else
      let t := search y.1 z.key z.rest z.held
      ⟨t.slots,t.table,y.2.cost+t.cost⟩
termination_by _ _ xs _ => xs.length
decreasing_by exact invoke_shorter bs xs

theorem search_eq (u : Program.State b) (xs : Rows (Program.State b) R) (good : Sound xs)
    (tail : List Bool) (a : Tally (List Bool)) :
    search (marks b) (encodeKey u) (TableTape.pack (xs.map Prod.fst) ++ tail) a =
      ⟨marks b,TableTape.seek b (encodeKey u) (TableTape.pack (xs.map Prod.fst) ++ tail) a,
        probeSum payment u xs⟩ := by
  induction xs generalizing a with
  | nil => simp only [List.map_nil,TableTape.pack,List.cons_append,search,TableTape.seek,probeSum]
  | cons p xs ih =>
    obtain ⟨v,x⟩ := p
    have hv := Child.label_good v (good (v,x) (by simp))
    have rest : Sound xs := fun y hy => good y (List.mem_cons_of_mem _ hy)
    have cmp : compareBits (encodeKey u) (encodeKey v) = equalKey u v := rfl
    simp only [List.map_cons,TableTape.pack,List.cons_append,List.append_assoc]
    rw [search,TableTape.seek,invoke_key v hv,probeRecord_key]
    by_cases hit : u = v
    · simp only [compareRow_key,probeSpec,cmp,equalKey_iff,probeSum,if_pos hit,add_zero]
    · simp only [compareRow_key,probeSpec,cmp,equalKey_iff,probeSum,if_neg hit,ih (good := rest)]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.compareRow_key
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.search_eq
