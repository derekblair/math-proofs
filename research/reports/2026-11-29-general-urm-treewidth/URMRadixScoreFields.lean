import URMRadixScoreTable

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
open URMTreewidth

/-- Fixed wiring. A block of d consecutive bits, least significant first. -/
def slice (x : ℕ → Bool) (o d : ℕ) : Bus d := fun i => x (o + i.val)

theorem slice_succ (x : ℕ → Bool) (o d : ℕ) :
    number (d+1) (slice x o (d+1)) = bit (x o) + 2 * number d (slice x (o+1) d) := by
  have tail : (fun j : Fin d => slice x o (d+1) j.succ) = slice x (o+1) d := by
    funext j
    change x (o + (j.val + 1)) = x (o + 1 + j.val)
    exact congrArg x (by omega)
  rw [number,tail] <;> rfl

theorem slice_split (x : ℕ → Bool) (o a b : ℕ) :
    number (b+a) (slice x o (b+a)) =
      number a (slice x o a) + 2^a * number b (slice x (o+a) b) := by
  induction a generalizing o with
  | zero => simp [number]
  | succ a ih =>
    rw [Nat.add_succ,slice_succ x o (b+a),slice_succ x o a,ih,
      show o+1+a = o+(a+1) by omega,pow_succ]
    ring

theorem slice_value (x : ℕ → Bool) (n o d : ℕ) (fit : o+d ≤ n) :
    number d (slice x o d) = number n (slice x 0 n) / 2^o % 2^d := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le fit
  have eq : o+d+b = b+d+o := by omega
  rw [eq,slice_split x 0 o (b+d),Nat.zero_add,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (number_lt o _),zero_add,slice_split x o d b,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (number_lt d _)]

def paddedBits {n : ℕ} (x : Bus n) (i : ℕ) := if h : i < n then x ⟨i,h⟩ else false

/-- No arithmetic circuit for division is needed at the output.
All m+1 fields are fixed projections of the same residue bus. -/
def fieldBits (m : ℕ) (x : Bus (width m)) (i : Fin (m+1)) :=
  slice (paddedBits x) ((m+1)*i.val) (m+1)

theorem fieldBits_spec (m : ℕ) (x : Bus (width m)) (i : Fin (m+1)) :
    number (m+1) (fieldBits m x i) = (decode m x).val / (base m)^i.val % base m := by
  have full : slice (paddedBits x) 0 (width m) = x := by
    funext j
    simp [slice,paddedBits,j.isLt]
  have fit : (m+1)*i.val + (m+1) ≤ width m := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ i.isLt
  have small : number (width m) x < modulus m := by
    rw [bits]
    exact number_lt (width m) x
  letI : NeZero (modulus m) := ⟨(pow_pos (positive m) (m+1)).ne'⟩
  rw [fieldBits,slice_value _ _ _ _ fit,full,decode,ZMod.val_natCast_of_lt small,base,pow_mul]

/-- The actual wire answer, with the output size chosen by a fixed
block of wires. The key program and branch inputs are still supplied. -/
theorem wire_histogram {V : Type} [LinearOrder V] [Fintype V]
    {G : SimpleGraph V} {t : ℕ} {td : NiceTD V} {a : Input V}
    (h : td.RootValid G t) (req : (↑a.required : Set (Sym2 V)) ⊆ G.edgeSet)
    (B : ℕ) (hw : ∀ e ∈ td.introEdges, (a.weight e).natAbs ≤ 2^B) :
    let m := td.introEdges.card
    let n := Nat.log 2 m + 1 + B
    let p := compile (base m : Word m) (instructions a t td)
    let answer := wireLookup (key (initial (t+1))) (wireTable n p)
    (answer = none ↔ ∀ w, ¬ (uniqueAt G a w).Nonempty) ∧
    ∀ v, answer = some v →
      let z := score n v.objective
      (uniqueAt G a z).Nonempty ∧ (∀ w, (uniqueAt G a w).Nonempty → w ≤ z) ∧
      ∀ i : Fin (m+1), number (m+1) (fieldBits m v.residue i) =
        ((uniqueAt G a z).filter (fun M => M.card = i.val)).card := by
  intro m n p answer
  have eq : answer.map readValue = packed a t td := scheduled_value_result a h.1 B hw
  obtain ⟨absent,found⟩ := histogram h req
  constructor
  · rw [← absent,← eq]
    cases answer <;> simp
  intro v hv
  have hit : packed a t td = some (readValue v) := by rw [← eq,hv] <;> rfl
  obtain ⟨feasible,best,fields⟩ := found _ hit
  exact ⟨feasible,best,fun i => (fieldBits_spec m v.residue i).trans (fields i.val)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.slice_succ
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.slice_split
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.slice_value
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.fieldBits_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.wire_histogram
