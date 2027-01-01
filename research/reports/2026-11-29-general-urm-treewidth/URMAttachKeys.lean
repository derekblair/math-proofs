import URMAttachBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Linker Linker.Producer KeyBits KeyBits.Canon Selector
variable {b w h n m : ℕ}

/-- A competition may change the clock and operand. It never
changes the order of the keys seen by the parent. -/
theorem place_keys (s : Buffer w h n m) (x : Operand w h n m)
    (u : State b) (ys : List (State b)) (xs : Entries w h n m)
    (eq : xs.map Prod.fst = ys.map encodeKey) :
    (placeBits s (encodeKey u) x xs).value.rows.map Prod.fst =
      (remember u ys).value.map encodeKey := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons => simp at eq
  | cons v ys ih =>
    cases xs with
    | nil => simp at eq
    | cons a xs =>
      obtain ⟨k,y⟩ := a
      simp only [List.map_cons,List.cons.injEq] at eq
      obtain ⟨rfl,tail⟩ := eq
      have cmp : compareBits (encodeKey u) (encodeKey v) = equalKey u v := rfl
      by_cases ok : (equalKey u v).value = true
      · simp only [placeBits,cmp,remember,if_pos ok,List.map_cons,tail]
      · simp only [placeBits,cmp,remember,if_neg ok,List.map_cons,ih xs tail]

theorem node_keys (s : Buffer w h n m) (us : List (State b))
    (js : List (Linker.Task w h n m)) (eq : js.length = us.length) :
    (Linker.node s (us.map payload) js).value.rows.map Prod.fst =
      (distinctRows us).value.map encodeKey := by
  induction us generalizing js with
  | nil => cases js <;> rfl
  | cons u us ih =>
    cases js with
    | nil => simp at eq
    | cons j js =>
      have len : js.length = us.length := Nat.succ.inj eq
      let d := (Linker.node s (us.map payload) js).value
      let x := perform d.buf j
      change (placeBits x.1 (render (payload u)).value x.2 d.rows).value.rows.map Prod.fst =
        (remember (representative u).value (distinctRows us).value).value.map encodeKey
      rw [render_spec,representative_spec]
      exact place_keys x.1 x.2 (labelOf u) _ _ (ih js len)

theorem raw_keys (s : Buffer w h n m) (t : Tree b)
    (js : List (Linker.Task w h n m)) (eq : js.length = (rawInput m t).length) :
    (Linker.node s (rawInput m t) js).value.rows.map Prod.fst =
      (keys m t).map encodeKey := by
  rw [← raw_payloads] at eq ⊢
  rw [List.length_map] at eq
  rw [node_keys s _ js eq,distinct_raw] <;> rfl

theorem pump_empty (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (p : JobTape.Bank) (eq : js.length = us.length) :
    (pump js ⟨us,p⟩).pending = [] := by
  induction js generalizing us p with
  | nil => cases us with
    | nil => rfl
    | cons => simp at eq
  | cons j js ih =>
    cases us with
    | nil => simp at eq
    | cons u us => exact ih us (JobTape.deliver p u j) (Nat.succ.inj eq)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.place_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.node_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.raw_keys
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.pump_empty
