import URMProducerTags

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open Finset Dense Sequential Routing Template

/-- Dense input records have four flags and the signed weight field.
The implicit record position supplies both endpoint words. -/
abbrev Fields (n : ℕ) := Bus (2+(n+1)) × Bool × Bool

def pairFields (n : ℕ) : Codec (Fields n) :=
  let p := (raw (2+(n+1))).pair (flagBit.pair flagBit)
  ⟨record p,Sequential.fetch p,by
    intro x tail
    rw [fetch_record]
    simp only [record,List.length_ofFn]⟩

variable {n w : ℕ}

def withTags : List (Bus w) → List (Fields n) → List (PairData w n)
  | t::ts, x::xs => ⟨t,x.1,x.2.1,x.2.2⟩ :: withTags ts xs
  | _, _ => []

def readDense (d q n : ℕ) (xs : List Bool) : Readout (Output (List (PairData (d+d) n))) :=
  let z := pairTags d q
  let a := takeFields (pairFields n) z.value.length xs
  ⟨⟨withTags z.value a.value,z.gates⟩,a.rest,a.reads⟩

theorem field_bits (xs : List (Fields n)) :
    (xs.flatMap (pairFields n).write).length = xs.length * ((2+(n+1))+2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have size : ((pairFields n).write x).length = (2+(n+1))+2 := by
      simp only [pairFields,record,List.length_ofFn]
    rw [List.flatMap_cons,List.length_append,size,ih,List.length_cons,Nat.succ_mul,add_comm]

variable {V : Type} [LinearOrder V] [Fintype V]

def dataAt (n : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) (e : Sym2 V) : Fields n :=
  ((socketLayout n).write (pairSocket n a e),decide (e ∈ Q),decide (e ∈ D))

theorem attach_tags (n : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) (es : List (Sym2 V)) :
    withTags (es.map (edgeCode V).bits) (es.map (dataAt n a Q D)) =
      es.map (pairData (edgeCode V) n a Q D) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,withTags,ih,dataAt,pairData]

def denseBits (n : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :=
  ((ordered (allPairs V)).map (dataAt n a Q D)).flatMap (pairFields n).write

theorem dense_length (n : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) :
    (denseBits n a Q D).length = (allPairs V).card * ((2+(n+1))+2) := by
  rw [denseBits,field_bits,List.length_map,ordered_length]

theorem read_dense (n : ℕ) (a : Input V) (Q D : Finset (Sym2 V)) (tail : List Bool) :
    readDense (vertexLog V+1) (Fintype.card V) n (denseBits n a Q D ++ tail) =
      ⟨⟨inputRows (edgeCode V) n a Q D,Fintype.card V * (5*(vertexLog V+1))⟩,
        tail,(denseBits n a Q D).length⟩ := by
  have h := take_fields (pairFields n) ((ordered (allPairs V)).map (dataAt n a Q D)) tail
  rw [List.length_map] at h
  simp only [readDense,tags_spec,List.length_map,denseBits,h,attach_tags,inputRows]

theorem guard_length (n : ℕ) (a : Input V) (Q D E : Finset (Sym2 V)) :
    (inputRows (edgeCode V) n a Q D).length - E.card = (outside E).card := by
  rw [inputRows,List.length_map,ordered_length]
  exact (card_sdiff_of_subset (show E ⊆ allPairs V from fun e _ => allPairs_mem e)).symm

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.field_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.attach_tags
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.dense_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.read_dense
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.guard_length
