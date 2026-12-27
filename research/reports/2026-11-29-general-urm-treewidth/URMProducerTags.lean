import URMProducerTriangle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
open Dense Routing Finset

variable {d : ℕ}

/-- Retain the words before incrementing. The last, unused counter
also fits when the length is the vertex count. -/
def countWords : ℕ → Bus d → Output (List (Bus d))
  | 0, _ => ⟨[],0⟩
  | q+1, x =>
    let y := tick x
    let z := countWords q y.value
    ⟨x::z.value,z.gates+y.gates⟩

theorem count_words (q j : ℕ) (fit : j+q < 2^d) :
    countWords q (digits d j) =
      ⟨List.ofFn (fun i : Fin q => digits d (j+i.val)),q*(5*d)⟩ := by
  induction q generalizing j with
  | zero => simp [countWords]
  | succ q ih =>
    have next := tick_value (h := d) (k := j) (by omega)
    have tail := ih (j+1) (by omega)
    have same (i : Fin q) : j+1+i.val = j+i.succ.val := by
      change j+1+i.val = j+(i.val+1)
      omega
    simp only [countWords,next,tail,tick_gates,List.ofFn_succ,Nat.succ_mul,same,Fin.val_zero,add_zero]

variable {V : Type} [LinearOrder V] [Fintype V]

theorem vertex_words :
    countWords (Fintype.card V) (digits (vertexLog V+1) 0) =
      ⟨(vertices V).map (vertexCode V).bits,Fintype.card V * (5*(vertexLog V+1))⟩ := by
  let U := (univ : Finset V)
  have len : U.card = Fintype.card V := card_univ
  have fit : 0+U.card < 2^(vertexLog V+1) := by
    rw [zero_add,len]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have point (i : Fin U.card) :
      (vertexCode V).bits (U.orderEmbOfFin rfl i) = digits (vertexLog V+1) (0+i.val) := by
    have inv : vertexIndex (U.orderEmbOfFin rfl i) = i :=
      (U.orderIsoOfFin rfl).symm_apply_apply i
    have small : 0+i.val < 2^(vertexLog V+1) := by
      have hi := i.isLt
      omega
    apply number_injective (vertexLog V+1)
    rw [vertexCode_value,inv,number_digits _ _ small,zero_add]
  have eq : (vertices V).map (vertexCode V).bits =
      List.ofFn (fun i : Fin U.card => digits (vertexLog V+1) (0+i.val)) := by
    rw [vertices,List.map_ofFn]
    apply congrArg List.ofFn
    exact funext point
  rw [eq,← len]
  exact count_words U.card 0 fit

def pairTags (d q : ℕ) : Output (List (Bus (d+d))) :=
  let a := countWords q (digits d 0)
  ⟨(triangle a.value).map (fun p => concatenate p.1 p.2),a.gates⟩

/-- Each position has the exact edge word expected by stable
compaction. The diagonal positions are included for guard checks. -/
theorem tags_spec :
    pairTags (vertexLog V+1) (Fintype.card V) =
      ⟨(ordered (allPairs V)).map (edgeCode V).bits,Fintype.card V * (5*(vertexLog V+1))⟩ := by
  let f := (vertexCode V).bits
  let g := fun p : V ×ₗ V => concatenate (f (ofLex p).1) (f (ofLex p).2)
  have words := congrArg (List.map g) (triangle_eq (V := V))
  simp only [pairTags,vertex_words,triangle_map,List.map_map]
  rw [List.map_map,List.map_map] at words
  exact congrArg (fun xs => Output.mk xs (Fintype.card V * (5*(vertexLog V+1)))) words

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.count_words
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.vertex_words
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Producer.tags_spec
