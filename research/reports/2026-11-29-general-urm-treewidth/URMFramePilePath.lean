import URMFrameRaw
import URMStreamReturnTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain
open Forest Forest.TableTape KeyBits KeyBits.Canon URMChoice Linker.Producer
open Forest.Stream.Returns (Head getBit)
variable {b k : ℕ} {R : Type} [CommRing R]

/-- One actual head read per bit. Include both ends of the path,
and keep the free cells in the size at every intermediate read. -/
inductive Reads (k : ℕ) : Head → List Bool → Head → Prop where
  | done (p : Head) (size : p.live.length + p.free.length = k) : Reads k p [] p
  | bit {p q r : Head} {x : Bool} {xs : List Bool}
      (size : p.live.length + p.free.length = k)
      (move : getBit p = some (x,q)) (rest : Reads k q xs r) : Reads k p (x::xs) r

theorem read_bits (xs s f : List Bool) (size : (xs ++ s).length + f.length = k) :
    Reads k ⟨xs ++ s,f⟩ xs ⟨s,xs.reverse ++ f⟩ := by
  induction xs generalizing f with
  | nil => exact .done _ size
  | cons x xs ih =>
    rw [List.cons_append,List.reverse_cons,List.append_assoc,List.singleton_append]
    refine Reads.bit (q := ⟨xs ++ s,x::f⟩) size rfl (ih (x::f) ?_)
    simp only [List.cons_append,List.length_cons] at size ⊢
    omega

/-- The frame decides the key and the next boundary. A path
witness must consume exactly those bits and reach that boundary.
Keep the full insertion result, including both traffic and work. -/
inductive Walk (b k : ℕ) : Head → Loop → Head → Loop → Prop where
  | stay (p : Head) (a : Loop) (size : p.live.length + p.free.length = k) : Walk b k p a p a
  | row (xs f : List Bool) (a : Loop) (q : Head)
      (take : Reads k ⟨true::xs,f⟩ (true::(invoke a.slots xs).2.key) q)
      (rest : q.live = (invoke a.slots xs).2.rest) :
      Walk b k ⟨true::xs,f⟩ a q (acceptRow b (invoke a.slots xs) a.table a.cost)
  | stop (f : List Bool) (a : Loop)
      (take : Reads k ⟨[false],f⟩ [false] ⟨[],false::f⟩) :
      Walk b k ⟨[false],f⟩ a ⟨[],false::f⟩ {a with table := stopDrain a.table}
  | chain {p q r : Head} {a d e : Loop} :
      Walk b k p a q d → Walk b k q d r e → Walk b k p a r e

def startRows (b : ℕ) : Loop := ⟨marks b,⟨[false],0,2,0⟩,0⟩

def afterRows (xs : Rows (Program.State b) R) : Loop :=
  let us := xs.map Prod.fst
  ⟨marks b,us.foldr popRow ⟨[false],0,2,0⟩,
    rawCost us+collectionSum payment (mapKeys labelOf xs)⟩

theorem one_row (u : Program.State b) (x : URMChoice.Value R) (hu : Good (labelOf u))
    (xs : Rows (Program.State b) R) (good : Sound (mapKeys labelOf xs))
    (s f : List Bool) (size : ((true::encodeKey u) ++ s).length + f.length = k) :
    Walk b k ⟨(true::encodeKey u) ++ s,f⟩ (afterRows xs)
      ⟨s,(true::encodeKey u).reverse ++ f⟩ (afterRows ((u,x)::xs)) := by
  have table := gathered_rows xs
  simp only [gatherTape,drain_pile,drain_stop,stopDrain] at table
  have step := acceptRow_eq u hu s ((xs.map Prod.fst).foldr popRow ⟨[false],0,2,0⟩)
    (rawCost (xs.map Prod.fst)+collectionSum payment (mapKeys labelOf xs)) _
    (sound_collect good) table
  have eq : acceptRow b (invoke (marks b) (encodeKey u ++ s))
      (afterRows xs).table (afterRows xs).cost = afterRows ((u,x)::xs) := by
    have cons : mapKeys labelOf ((u,x)::xs) = (labelOf u,x)::mapKeys labelOf xs := rfl
    simp only [afterRows,step,cons,List.map_cons,List.foldr_cons,collectionSum]
    simp only [rawCost,List.map_cons,List.sum_cons] <;> congr 1 <;> omega
  rw [← eq]
  refine Walk.row (encodeKey u ++ s) f (afterRows xs) _ ?_ ?_
  · simp only [afterRows,invoke_key u hu]
    exact read_bits (true::encodeKey u) s f size
  · simp only [afterRows,invoke_key u hu]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain.read_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.Plain.one_row
