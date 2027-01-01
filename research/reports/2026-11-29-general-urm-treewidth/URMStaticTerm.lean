import URMStaticGates

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
open URMChoice

/-- The only variable inputs. The weight buses are already biased.
The compiler will not receive any of these wires. -/
structure Ports (V : Type) (n : ℕ) where
  required : Sym2 V → Bool
  allowed : Sym2 V → Bool
  weight : Sym2 V → Bus (n+1)

/-- Expressions name wires. Repeated occurrences may refer to one
output of an earlier block, as certified by the construction rules. -/
inductive Term (V : Type) (m : ℕ) where
  | off
  | fixed (v : Value (Word m))
  | skip (e : Sym2 V) (c : Word m)
  | take (e : Sym2 V) (c : Word m)
  | mul (x y : Term V m)
  | alt (x y : Term V m)

variable {V : Type} {m n : ℕ}

def run (p : Ports V n) : Term V m → Cell n m
  | .off => ⟨false,loadValue n (0,0)⟩
  | .fixed v => ⟨true,loadValue n v⟩
  | .skip e c => ⟨Bool.xor (p.required e) true,loadValue n (0,c)⟩
  | .take e c => ⟨p.allowed e,⟨p.weight e,encode m c⟩⟩
  | .mul x y => (product (run p x) (run p y)).value
  | .alt x y => (compete (run p x) (run p y)).value

variable [DecidableEq V] (a : Input V)

def ports (n : ℕ) : Ports V n :=
  ⟨fun e => decide (e ∈ a.required),fun e => decide (e ∈ a.allowed),
    fun e => biased n (a.weight e)⟩

def meaning : Term V m → Option (Value (Word m))
  | .off => none
  | .fixed v => some v
  | .skip e c => if e ∈ a.required then none else some (0,c)
  | .take e c => if e ∈ a.allowed then some (a.weight e,c) else none
  | .mul x y => tensor (meaning x) (meaning y)
  | .alt x y => plus (meaning x) (meaning y)

/-- Reserve the same score range even for disabled alternatives. -/
def allowance : Term V m → ℕ
  | .off => 0
  | .fixed v => v.1.natAbs
  | .skip _ _ => 0
  | .take e _ => (a.weight e).natAbs
  | .mul x y => allowance x + allowance y
  | .alt x y => max (allowance x) (allowance y)

theorem magnitude (z : Term V m) (v : Value (Word m)) (h : meaning a z = some v) :
    v.1.natAbs ≤ allowance a z := by
  induction z generalizing v with
  | off => simp [meaning] at h
  | fixed x =>
    rw [meaning] at h
    cases Option.some.inj h
    exact le_rfl
  | skip e c =>
    rw [meaning] at h
    split at h
    · contradiction
    · cases Option.some.inj h; exact le_rfl
  | take e c =>
    rw [meaning] at h
    split at h
    · cases Option.some.inj h; exact le_rfl
    · contradiction
  | mul x y ix iy =>
    rw [meaning] at h
    cases hx : meaning a x with
    | none => simp [hx,tensor] at h
    | some u =>
      rw [hx,tensor,scale] at h
      obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ix u hx) (iy w hw))
  | alt x y ix iy =>
    rw [meaning] at h
    rw [allowance]
    cases hx : meaning a x with
    | none =>
      rw [hx,plus] at h
      exact (iy v h).trans (le_max_right _ _)
    | some u =>
      cases hy : meaning a y with
      | none =>
        rw [hx,hy,plus] at h
        cases Option.some.inj h
        exact (ix u hx).trans (le_max_left _ _)
      | some w =>
        rw [hx,hy,plus] at h
        cases Option.some.inj h
        change (max u.1 w.1).natAbs ≤ _
        rcases le_total u.1 w.1 with l|l
        · rw [max_eq_right l]; exact (iy w hy).trans (le_max_right _ _)
        · rw [max_eq_left l]; exact (ix u hx).trans (le_max_left _ _)

theorem run_spec (z : Term V m) (cap : allowance a z < 2^n) :
    readCell (run (ports a n) z) = meaning a z := by
  induction z with
  | off => rfl
  | fixed v => exact congrArg some (load_spec n v cap)
  | skip e c =>
    have h : readValue (loadValue n (0,c)) = (0,c) := load_spec _ _ cap
    by_cases he : e ∈ a.required <;> simp [run,ports,readCell,meaning,he,h]
  | take e c =>
    have h : readValue (Wires.mk (biased n (a.weight e)) (encode m c)) = (a.weight e,c) :=
      Prod.ext (score_biased n _ cap) (decoded m c)
    by_cases he : e ∈ a.allowed <;> simp [run,ports,readCell,meaning,he,h]
  | alt x y ix iy =>
    rw [allowance,max_lt_iff] at cap
    rw [run,compete_spec,meaning,ix cap.1,iy cap.2]
  | mul x y ix iy =>
    rw [allowance] at cap
    have lhs := ix (by omega)
    have rhs := iy (by omega)
    rw [run,meaning,← lhs,← rhs]
    apply product_spec
    intro hx hy
    rw [readCell,if_pos hx] at lhs
    rw [readCell,if_pos hy] at rhs
    exact (Int.natAbs_add_le ..).trans_lt
      ((Nat.add_le_add (magnitude a x _ lhs.symm) (magnitude a y _ rhs.symm)).trans_lt cap)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.magnitude
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.run_spec
