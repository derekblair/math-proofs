import URMCodeCycle
import URMCodeProduct

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {I : Type} {d : ℕ}

def resetStrip (d : ℕ) (mask : List Bool) : Strip d :=
  mask.map fun enabledBit => (enabledBit,digits d 0)

variable [Fintype I]

/-- Register contents associated with a mathematical proposal. -/
def encodeStrip (d : ℕ) (xs : List (Option I)) (c : Code I) : Strip d :=
  xs.map fun x => (x.isSome,digits d (digit c x))

variable [DecidableEq I]

theorem encode_put (d : ℕ) (xs : List (Option I)) (i : I) (fresh : i ∉ active xs)
    (v : Fin (Fintype.card I+1)) (c : Code I) :
    encodeStrip d (some i :: xs) (put i v c) =
      (true,digits d v.val) :: encodeStrip d xs c := by
  have same : encodeStrip d xs (put i v c) = encodeStrip d xs c := by
    apply List.map_congr_left
    intro x hx
    cases x with
    | none => rfl
    | some j =>
      have ne : j ≠ i := by
        intro h
        subst j
        exact fresh ((active_mem xs i).mpr hx)
      simp only [digit,put,if_neg ne]
  change (true,digits d (put i v c i).val) :: encodeStrip d xs (put i v c) = _
  rw [same,put,if_pos rfl]

theorem encode_blocks (d : ℕ) (xs : List (Option I)) (i : I) (fresh : i ∉ active xs)
    (cs : List (Code I)) :
    ((indices (Fintype.card I+1)).flatMap (fun v => cs.map (put i v))).map
      (encodeStrip d (some i::xs)) =
    blocks (cs.map (encodeStrip d xs))
      (List.ofFn (fun v : Fin (Fintype.card I+1) => digits d v.val)) := by
  have words : List.ofFn (fun v : Fin (Fintype.card I+1) => digits d v.val) =
      (indices (Fintype.card I+1)).map (fun v => digits d v.val) := by
    rw [indices,List.map_ofFn] <;> rfl
  rw [words]
  simp only [blocks,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,
    encode_put d xs i fresh]

/-- Blanks do not split a block. The empty layout still emits once.
There is a single carry out, after the final mathematical proposal. -/
theorem pulses_product (xs : List (Option I)) (nd : (active xs).Nodup)
    (fit : Fintype.card I < 2^d) :
    Pulses (digits d (Fintype.card I))
      ((product (indices (Fintype.card I+1)) xs).map (encodeStrip d xs))
      (false,resetStrip d (xs.map Option.isSome)) (true,resetStrip d (xs.map Option.isSome)) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    cases x with
    | none =>
      have h := pulses_extend (false,digits d 0) (ih nd)
      rw [extend_hold] at h
      simp only [extendPhase,wheel_skip,List.map_map] at h
      rw [product]
      exact h
    | some i =>
      have h : (i :: active xs).Nodup := nd
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
      rw [product,encode_blocks d xs i fresh]
      exact pulses_cycle _ fit (ih tail)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.encode_put
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.encode_blocks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pulses_product
