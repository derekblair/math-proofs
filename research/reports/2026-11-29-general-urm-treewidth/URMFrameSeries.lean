import URMFrameSupply
import URMStreamMarkHead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open Forest Forest.Stream KeyBits KeyBits.Canon Linker.Template
variable {b : ℕ} {α : Type}

structure Batch (α : Type) where
  value : α
  slots : List Bool
  rest : List Bool
  cost : ℕ

/-- Consume one frame per stack mark. The caller sees the key
bits in description order. No row marker occurs on this tape. -/
def fields (step : α → List Bool → α) :
    List Bool → List Bool → List Bool → α → ℕ → Batch α
  | true::ms, bs, xs, a, p =>
    let z := invoke bs xs
    fields step ms z.1 z.2.rest (step a z.2.key) (p+z.2.cost)
  | _, bs, xs, a, p => ⟨a,bs,xs,p⟩

def small (p : Payload b) := p.privateCount ≤ 3*b ∧ p.edgeCount ≤ 3*b

theorem fields_eq (step : α → List Bool → α) (us : List (Payload b))
    (good : ∀ u ∈ us, small u) (l tail : List Bool) (a : α) (p : ℕ) :
    fields step (tag us.length l) (marks b) (us.flatMap (payloadField b).write ++ tail) a p =
      ⟨us.foldl (fun v u => step v ((payloadField b).write u)) a,marks b,tail,
        p+(us.map rate).sum⟩ := by
  induction us generalizing a p with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨left,right⟩ := good u (by simp)
    have rest : ∀ v ∈ us, small v := fun v hv => good v (List.mem_cons_of_mem _ hv)
    simp only [List.length_cons,tag,List.flatMap_cons,List.append_assoc,fields,
      invoke_payload u left right,ih rest,List.foldl_cons,List.map_cons,List.sum_cons,add_assoc]

def group (step : α → List Bool → α) (l r bs xs : List Bool) (a : α) : Batch α :=
  let z := Marks.Head.fill xs (false::l) r.tail
  fields step z.1.1.value bs z.1.1.rest a 0

theorem group_eq (step : α → List Bool → α) (us : List (Payload b))
    (good : ∀ u ∈ us, small u) (l r tail : List Bool) (a : α) :
    group step l r (marks b) ((series (payloadField b)).write us ++ tail) a =
      ⟨us.foldl (fun v u => step v ((payloadField b).write u)) a,marks b,tail,
        (us.map rate).sum⟩ := by
  have h := Marks.save_tag us.length (us.flatMap (payloadField b).write) tail 0 l
  simp only [zero_add,tag] at h
  simp only [group,Marks.Head.fill_eq,series,h,fields_eq step us good,zero_add]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.fields_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.group_eq
