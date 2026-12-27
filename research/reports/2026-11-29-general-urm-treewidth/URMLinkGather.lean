import URMLinkTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
open Assembly KeyBits KeyBits.Canon URMChoice

variable {V : Type} {b w h n m : ℕ}

/-- A payload and a task travel together. The outer counter counts
key gates. Register work is accumulated inside the shared buffer. -/
def foldWith (keyBits : Payload b → Output (List Bool)) (s : Buffer w h n m) :
    List (Payload b × Task w h n m) → Output (Pool w h n m)
  | [] => ⟨⟨s,[]⟩,0⟩
  | (u,j)::xs =>
    let a := foldWith keyBits s xs
    let z := perform a.value.buf j
    let k := keyBits u
    let d := placeBits z.1 k.value z.2 a.value.rows
    ⟨d.value,a.gates+k.gates+d.gates⟩

def foldBits (s : Buffer w h n m) (xs : List (Payload b × Task w h n m)) :=
  foldWith render s xs

def inputsOf (h n : ℕ) (p : BitField (Sym2 V) w) (xs : Jobs (Payload b) V m) :=
  xs.map fun z => (z.1,taskOf h n p z.2)

theorem fold_spec (p : BitField (Sym2 V) w) (s : Book V n m) (xs : Jobs (Payload b) V m)
    (fit : (runJobs s xs).value.book.length < 2^h) :
    foldBits (snapshot h p s) (inputsOf h n p xs) =
      ⟨pack h p (runJobs s xs).value,(runJobs s xs).gates⟩ := by
  unfold foldBits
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
    rw [cons,foldWith,ih prior]
    have run := perform_spec p y.book j small
    have put := place_spec p z.1 k z.2 y.rows fit
    dsimp only [y,z,k] at run put
    simp only [pack,run,put]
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
theorem node_spec (p : BitField (Sym2 V) w) {t : ℕ}
    (a : Frame V n m) (tree : Tree (t+1))
    (fit : (stepBits a tree).value.book.length < 2^h) :
    node (snapshot h p a.book) (rawInput m tree) (a.ops.map (taskOf h n p)) =
      ⟨pack h p (stepBits a tree).value,(stepBits a tree).gates⟩ := by
  have eq := fold_spec p a.book (mapKeys payload
    (List.zip ((rawRows (base m : Word m) tree).map Prod.fst) a.ops)) (h := h) fit
  rw [← zip_inputs,List.map_map] at eq
  exact eq

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.fold_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.zip_inputs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.node_spec
