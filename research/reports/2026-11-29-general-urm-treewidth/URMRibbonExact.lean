import URMRibbonReserve

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
variable {α β : Type} {d e : ℕ}

/-- The reverse layout identity is needed here because a short
source is padded before mask updates, and its bits can be arbitrary. -/
def Lossless (p : Layout α d) := ∀ x, p.write (p.parse x) = x

theorem pair_lossless {p : Layout α d} {q : Layout β e}
    (hp : Lossless p) (hq : Lossless q) : Lossless (p.pair q) := by
  intro x
  change concatenate (p.write (p.parse (front d e x))) (q.write (q.parse (back d e x))) = x
  rw [hp _,hq _]
  apply List.ofFn_injective
  have h := split_bits d e x []
  simp only [List.append_nil] at h
  rw [Assembly.list_concat]
  exact h.symm

theorem flag_lossless : Lossless flagBit := by
  intro x
  funext i
  have h : i = 0 := Subsingleton.elim _ _
  rw [h] <;> rfl

theorem socket_lossless (n : ℕ) : Lossless (socketLayout n) := by
  have a : Lossless (raw (n+1)) := fun _ => rfl
  intro x
  exact pair_lossless (pair_lossless flag_lossless flag_lossless) a x

theorem vector_lossless {p : Layout α d} (hp : Lossless p) (m : ℕ) :
    Lossless (p.vector m) := by
  induction m with
  | zero =>
    intro x
    exact funext fun i => Fin.elim0 i
  | succ m ih =>
    intro x
    have h := pair_lossless hp ih x
    simp only [Layout.vector,Layout.via,Fin.cases_zero,Fin.cases_succ]
    exact h

theorem bank_bits (n m : ℕ) (x : Bus (spanBits (2+(n+1)) m)) :
    frames (socketLayout n) ((bankLayout n m).parse x) = List.ofFn x :=
  congrArg List.ofFn (vector_lossless (socket_lossless n) m x)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.pair_lossless
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.flag_lossless
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.socket_lossless
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.vector_lossless
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.bank_bits
