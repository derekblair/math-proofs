import URMEndpointPath

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
open URMTreewidth
open Forest.Stream.Returns (Head)
open Endpoints (Pair)
variable {b k w : ℕ}

def words (es : List (Bus w)) : List Bool := es.flatMap (fun e => List.ofFn e)

theorem words_length (es : List (Bus w)) : (words es).length = es.length*w := by
  induction es with
  | nil => simp [words]
  | cons e es ih =>
    simp only [words,List.flatMap_cons,List.length_append,List.length_ofFn,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

def batch (ps : List (Pair k)) : Output (List Bool) :=
  let y := Dense.orientList k ps
  ⟨words y.value,y.gates⟩

theorem batch_length (ps : List (Pair k)) :
    (batch ps).value.length = (Endpoints.stream ps).length := by
  have len : (Dense.orientList k ps).value.length = ps.length := by
    induction ps <;> simp_all only [Dense.orientList,List.length_cons,List.length_nil]
  simp only [batch,words_length,len,Endpoints.stream_length]

def merge (x y : Output (List Bool)) : Output (List Bool) :=
  ⟨x.value ++ y.value,y.gates+x.gates⟩

theorem merge_assoc (x y z : Output (List Bool)) :
    merge (merge x y) z = merge x (merge y z) := by
  simp only [merge,List.append_assoc,add_assoc]

def single (x y : Bus (k+1)) : Output (List Bool) :=
  let z := Dense.orient k x y
  ⟨List.ofFn z.value,z.gates⟩

theorem batch_cons (e : Pair k) (ps : List (Pair k)) :
    batch (e::ps) = merge (single e.1 e.2) (batch ps) := by
  simp only [batch,Dense.orientList,merge,single,words,List.flatMap_cons]

theorem batch_append (ps qs : List (Pair k)) :
    batch (ps ++ qs) = merge (batch ps) (batch qs) := by
  induction ps with
  | nil => simp [batch,merge,words,Dense.orientList]
  | cons e ps ih => rw [List.cons_append,batch_cons,batch_cons,ih,merge_assoc]

/-- Normalize the very two registers used in the edge dispatch.
Only bits are retained. Sharing the register wires is assumed. -/
def packet (k : ℕ) : Head → Output (List Bool)
  | ⟨true::true::xs,f⟩ =>
    let x := Preorder.name (k+1) ⟨xs,true::true::f⟩
    let y := Preorder.name (k+1) x.2
    single x.1 y.1
  | _ => ⟨[],0⟩

def events : ℕ → Cursor b (k+1) → Output (List Bool)
  | 0, _ => ⟨[],0⟩
  | i+1, v => merge (packet k v.input) (events i (step v))

theorem events_add (i j : ℕ) (v : Cursor b (k+1)) :
    events (i+j) v = merge (events i v) (events j (run i v)) := by
  induction i generalizing v with
  | zero => simp [events,run,merge]
  | succ i ih => rw [Nat.succ_add,events,events,run,ih,merge_assoc]

theorem events_prefix (c : NiceTD (Bus (k+1))) (r : Bank (b+1) (k+1))
    (xs f dst s g : List Bool) (p : ℕ) :
    events c.nodeCount ⟨some r,⟨treeBits c ++ xs,f⟩,dst,⟨s,g⟩,p⟩ =
      batch (Dense.endpoints c) := by
  induction c generalizing r xs f dst s g p with
  | leaf => rfl
  | introV _ c ih | forgetV _ c ih | introE _ _ c ih =>
    simp only [NiceTD.nodeCount,events,treeBits,List.cons_append,List.append_assoc,
      packet,step,name_eq,ih,Dense.endpoints,batch_cons]
    <;> rfl
  | join l u il iu =>
    rw [NiceTD.nodeCount,events,events_add]
    simp only [treeBits,List.cons_append,List.append_assoc,packet,step,save_eq,il,
      run_prefix,resume_frame,iu,Dense.endpoints,batch_append]
    <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.words_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.batch_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.merge_assoc
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.batch_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.batch_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.events_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.events_prefix
