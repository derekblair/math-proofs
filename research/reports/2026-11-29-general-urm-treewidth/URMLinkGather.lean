import URMLinkTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly KeyBits KeyBits.Canon

variable {V : Type} {b w h n m : ℕ}

/-- A payload and a task travel together. The outer counter counts
key gates. Register work is accumulated inside the shared buffer. -/
def foldBits (s : Buffer w h n m) :
    List (Payload b × Task w h n m) → Output (Pool w h n m)
  | [] => ⟨⟨s,[]⟩,0⟩
  | (u,j)::xs =>
    let a := foldBits s xs
    let z := perform a.value.buf j
    let k := render u
    let d := placeBits z.1 k.value z.2 a.value.rows
    ⟨d.value,a.gates+k.gates+d.gates⟩

def inputsOf (h n : ℕ) (p : BitField (Sym2 V) w) (xs : Jobs (Payload b) V m) :=
  xs.map fun z => (z.1,taskOf h n p z.2)

theorem fold_spec (p : BitField (Sym2 V) w) (s : Book V n m) (xs : Jobs (Payload b) V m)
    (fit : (runJobs s xs).value.book.length < 2^h) :
    foldBits (snapshot h p s) (inputsOf h n p xs) =
      ⟨pack h p (runJobs s xs).value,(runJobs s xs).gates⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨u,j⟩ := a
    let y := (runJobs s xs).value
    let z := send y.book j
    let k := (render u).value
    change (insertBits z.1 k z.2 y.rows).value.book.length < 2^h at fit
    have small : z.1.length < 2^h := (insert_length z.1 k z.2 y.rows).trans_lt fit
    have prior := (send_length y.book j).trans_lt small
    have cons : inputsOf h n p ((u,j)::xs) = (u,taskOf h n p j)::inputsOf h n p xs := rfl
    rw [cons,foldBits,ih prior]
    simp only [pack,perform_spec p y.book j small,place_spec p z.1 k z.2 y.rows fit]
    <;> rfl

def tasks (h n : ℕ) (p : BitField (Sym2 V) w) {K : Type} (xs : Jobs K V m) :=
  xs.map fun z => taskOf h n p z.2

def rawInput (m : ℕ) (t : Tree b) :=
  (rawRows (base m : Word m) t).map fun z => payload z.1

theorem zip_inputs (h n : ℕ) (p : BitField (Sym2 V) w)
    (us : List (State b)) (js : List (Job V m)) :
    List.zip (us.map payload) (js.map (taskOf h n p)) =
      inputsOf h n p (mapKeys payload (List.zip us js)) := by
  induction us generalizing js with
  | nil => cases js <;> rfl
  | cons u us ih =>
    cases js with
    | nil => rfl
    | cons j js =>
      change (payload u,taskOf h n p j)::List.zip (us.map payload) (js.map (taskOf h n p)) =
        (payload u,taskOf h n p j)::inputsOf h n p (mapKeys payload (List.zip us js))
      rw [ih]

def node (s : Buffer w h n m) (us : List (Payload b)) (js : List (Task w h n m)) :=
  foldBits s (List.zip us js)

/-- Read exactly the ordered payloads used in runNode, retaining
repetitions. The capacity hypothesis concerns the final prefix only. -/
theorem node_spec (p : BitField (Sym2 V) w) (s : Book V n m) (t : Tree b)
    {xs : Jobs (State b) V m} {ys : Blocks (State b) V m}
    (g : Pairs (Ready s 2) xs ys)
    (a : Aligned ys (incoming (compile (base m : Word m) t)))
    (fit : (gather s xs).book.length < 2^h) :
    node (snapshot h p s) (rawInput m t) (tasks h n p xs) =
      ⟨pack h p (storedBatch (gather s xs)),nodeCost m t + nodeGates m t⟩ := by
  have spec := runNode_spec s t g a
  have room : (runNode s t (xs.map Prod.snd)).value.book.length < 2^h := by
    rw [spec]
    exact fit
  have eq := fold_spec p s (mapKeys payload
    (List.zip ((rawRows (base m : Word m) t).map Prod.fst) (xs.map Prod.snd))) (h := h) room
  rw [← zip_inputs] at eq
  unfold runNode at spec
  rw [spec] at eq
  simpa only [node,rawInput,tasks,nodeCost,incoming_gates,nodeGates,List.map_map,
    Function.comp_def] using eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.fold_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.zip_inputs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.node_spec
