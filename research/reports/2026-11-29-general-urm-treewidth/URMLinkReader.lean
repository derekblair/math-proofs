import URMLinkFields

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
open KeyBits.Canon Sequential

variable {b w n m : ℕ}

def depth : Script b w n m → ℕ
  | .leaf _ _ => 1
  | .one c _ _ => depth c + 1
  | .two l r _ _ => max (depth l) (depth r) + 1

/-- The two-bit node marker determines the nesting of the action
groups. Both subtree strings precede the fields of a join. -/
def tape : Script b w n m → List Bool
  | .leaf us xs =>
    false::false::((series (payloadField b)).write us ++ (series (seedField w n m)).write xs)
  | .one c us xs =>
    true::false::(tape c ++ (series (payloadField b)).write us ++
      (series (series (seedField w n m))).write xs)
  | .two l r us xs =>
    true::true::(tape l ++ tape r ++ (series (payloadField b)).write us ++
      (series (series (series (seedField w n m)))).write xs)

/-- The known node count bounds the depth. A truncated or malformed
string is outside the specification and gets a total fallback. -/
def parse (b w n m : ℕ) : ℕ → List Bool → Readout (Script b w n m)
  | _k+1, false::_::s =>
    let u := (series (payloadField b)).read s
    let x := (series (seedField w n m)).read u.rest
    ⟨.leaf u.value x.value,x.rest,u.reads+x.reads+2⟩
  | k+1, true::false::s =>
    let a := parse b w n m k s
    let u := (series (payloadField b)).read a.rest
    let x := (series (series (seedField w n m))).read u.rest
    ⟨.one a.value u.value x.value,x.rest,a.reads+u.reads+x.reads+2⟩
  | k+1, true::true::s =>
    let a := parse b w n m k s
    let d := parse b w n m k a.rest
    let u := (series (payloadField b)).read d.rest
    let x := (series (series (series (seedField w n m)))).read u.rest
    ⟨.two a.value d.value u.value x.value,x.rest,a.reads+d.reads+u.reads+x.reads+2⟩
  | _, s => ⟨.leaf [] [],s,0⟩

theorem parse_spec (data : Script b w n m) (k : ℕ) (le : depth data ≤ k) (tail : List Bool) :
    parse b w n m k (tape data ++ tail) = ⟨data,tail,(tape data).length⟩ := by
  revert k le tail
  induction data with
  | leaf us xs =>
    intro k le tail
    cases k with
    | zero => simp [depth] at le
    | succ k =>
      simp only [tape,List.cons_append,List.append_assoc,parse,Codec.correct,
        List.length_cons,List.length_append]
      <;> congr 1 <;> omega
  | one c us xs ih =>
    intro k le tail
    cases k with
    | zero => simp [depth] at le
    | succ k =>
      have sub : depth c ≤ k := Nat.le_of_succ_le_succ le
      simp only [tape,List.cons_append,List.append_assoc,parse,ih k sub,Codec.correct,
        List.length_cons,List.length_append]
      <;> congr 1 <;> omega
  | two l r us xs il ir =>
    intro k le tail
    cases k with
    | zero => simp [depth] at le
    | succ k =>
      have sub : max (depth l) (depth r) ≤ k := Nat.le_of_succ_le_succ le
      have hl := (le_max_left _ _).trans sub
      have hr := (le_max_right _ _).trans sub
      simp only [tape,List.cons_append,List.append_assoc,parse,il k hl,ir k hr,Codec.correct,
        List.length_cons,List.length_append]
      <;> congr 1 <;> omega

open URMTreewidth KeyBits
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ}

theorem depth_bound (p : BitField (Sym2 V) w) (n m : ℕ) (td : NiceTD V)
    (f : V → Fin (t+1)) : depth (script p n m td f) ≤ td.nodeCount := by
  induction td generalizing f with
  | leaf => exact le_rfl
  | introV v c ih => exact Nat.succ_le_succ (ih f)
  | forgetV v c ih =>
    exact Nat.succ_le_succ (ih (Program.restore (c.bag.erase v) f v))
  | introE u v c ih => exact Nat.succ_le_succ (ih f)
  | join l r il ir =>
    exact Nat.succ_le_succ (max_le ((il f).trans (Nat.le_add_right _ _))
      ((ir f).trans (Nat.le_add_left _ _)))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.parse_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Template.depth_bound
