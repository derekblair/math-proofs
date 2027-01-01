import URMRibbonSlice

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open HeadTape (Cursor draw)

theorem across (d e : ℕ) (h : Cursor) :
    List.ofFn (draw (d+e) h).1 =
      List.ofFn (draw d h).1 ++ List.ofFn (draw e (draw d h).2).1 ∧
    (draw (d+e) h).2 = (draw e (draw d h).2).2 := by
  induction d generalizing h with
  | zero => constructor <;> simp only [zero_add,draw,List.ofFn_zero,List.nil_append]
  | succ d ih =>
    obtain ⟨a,b⟩ := ih (HeadTape.step h)
    constructor <;> simp only [Nat.succ_add,draw,List.ofFn_succ,Fin.cases_zero,
      Fin.cases_succ,List.cons_append,a,b]

theorem split_draw (d e : ℕ) (h : Cursor) :
    (draw (d+e) h).1 = concatenate (draw d h).1 (draw e (draw d h).2).1 := by
  apply List.ofFn_injective
  rw [Assembly.list_concat,(across d e h).1]

theorem join_draw (d e : ℕ) (h : Cursor) :
    (draw e (draw d h).2).2 = (draw (d+e) h).2 :=
  (across d e h).2.symm

theorem decode {α : Type} {d : ℕ} (p : Layout α d) (v : Bus d) :
    (fetch p (List.ofFn v)).value = p.parse v := by
  have a := fetch_bits p v []
  rw [List.append_nil] at a
  rw [a]

theorem port_value {α : Type} {d : ℕ} (p : Layout α d) (h : Cursor) :
    p.parse (draw d h).1 = (fetch p h.src).value := by
  rw [(HeadTape.draw_spec d h).1] <;> rfl

theorem port_rest {α : Type} {d : ℕ} (p : Layout α d) (h : Cursor) :
    (draw d h).2.src = (fetch p h.src).rest :=
  (HeadTape.draw_spec d h).2.1

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.across
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.split_draw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.join_draw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.decode
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.port_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.port_rest
