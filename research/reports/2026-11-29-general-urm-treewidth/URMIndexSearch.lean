import URMIndexWrite

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Selector Sequential KeyBits.Canon
variable {w h n m : ℕ}

theorem shorter (w h n m : ℕ) (bits key held : List Bool) :
    (Sequential.fetch (argLayout w h n m) (probe bits key held).rest).rest.length <
      (true::bits).length :=
  Nat.lt_succ_of_le ((fetch_le w h n m _).trans
    (readKey_le bits.length bits key [] (true::held) false 0 le_rfl))

/-- Stop on the first equality or on the outer zero. Transfer
the old operand to scratch only on the unequal branch. Existing
comparison gates, new work, and the program clock stay separate. -/
def search (s : Buffer w h n m) (x : Operand w h n m) :
    List Bool → List Bool → List Bool → ℕ → ℕ → Store w h n m
  | [], _, held, g, c => rewind s held [] g c
  | false::tail, key, held, g, c => install s x key held tail g c
  | true::bits, key, held, g, c =>
    let v := probe bits key held
    let a := Sequential.fetch (argLayout w h n m) v.rest
    let d := c+v.work+2*a.reads
    if v.hit then replace s x a.value v.key v.held a.rest (g+v.gates) d
    else
      let z := TableTape.shiftBits (record (argLayout w h n m) a.value) v.held 0
      search s x a.rest v.key z.1 (g+v.gates) (d+2*z.2)
termination_by bits _ _ _ _ => bits.length
decreasing_by exact shorter w h n m bits key held

def visitCost (q u : ℕ) := 9*(2*u+2)+9*min q u+2*u+5

/-- Price of one call with empty scratch. The one final rewind
test belongs to the terminating branch, even for an empty table. -/
def price (key : List Bool) : Entries w h n m → ℕ
  | [] => miss (argWidth w h n m) key.length
  | (k,_)::xs =>
    let v := visitCost key.length k.length
    if (compareBits key k).value then v + 4*argWidth w h n m + 3*key.length + 2
    else v + 9*argWidth w h n m + price key xs

theorem search_tape (s : Buffer w h n m) (x : Operand w h n m) (key : List Bool)
    (xs : Entries w h n m) (tail held : List Bool) (g c : ℕ) :
    search s x (tape xs tail) key held g c =
      let d := placeBits s key x xs
      ⟨d.value.buf,held.reverse ++ tape d.value.rows tail,g+d.gates,
        c+5*held.length+price key xs⟩ := by
  induction xs generalizing held g c with
  | nil =>
    rw [show tape ([] : Entries w h n m) tail = false::tail from rfl,search,install_eq]
    rfl
  | cons a xs ih =>
    obtain ⟨k,y⟩ := a
    rw [tape,search]
    simp only [probe_eq,fetch_record,placeBits,price]
    by_cases eq : (compareBits key k).value = true
    · simp only [if_pos eq,replace_eq,List.reverse_append,List.reverse_reverse,
        List.length_append,List.length_reverse,label_length,tape_cons,row,List.append_assoc,
        forward,visitCost]
      congr 1 <;> omega
    · simp only [if_neg eq,TableTape.shiftBits_eq,ih,List.reverse_append,List.reverse_reverse,
        List.length_append,List.length_reverse,label_length,word_length,tape_cons,row,
        List.append_assoc,forward,visitCost]
      congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.search_tape
