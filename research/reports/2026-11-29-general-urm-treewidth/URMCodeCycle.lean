import URMCodeWheel

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
variable {d p : ℕ} {top : Bus d} {rs us : List (Strip d)} {s t u : Phase d}

/-- A trace lists the strips before each pulse. No row can follow
the first carry out of the whole strip. -/
def Pulses (top : Bus d) : List (Strip d) → Phase d → Phase d → Prop
  | [], s, t => s = t
  | x::xs, s, t => s = (false,x) ∧ Pulses top xs (roll top x).value t

theorem pulses_append (h : Pulses top rs s t) (g : Pulses top us t u) :
    Pulses top (rs ++ us) s u := by
  induction rs generalizing s with
  | nil =>
    change s = t at h
    subst s
    exact g
  | cons x xs ih =>
    rw [Pulses] at h
    rw [List.cons_append,Pulses]
    exact ⟨h.1,ih (s := (roll top x).value) h.2⟩

/-- A common leading register stays fixed within the suffix trace.
Only the last suffix pulse can change it. -/
theorem pulses_extend (x : Register d) (h : Pulses top rs s t) :
    Pulses top (rs.map (List.cons x)) (extendPhase top x s) (extendPhase top x t) := by
  induction rs generalizing s with
  | nil =>
    change s = t at h
    exact congrArg (extendPhase top x) h
  | cons y ys ih =>
    rw [Pulses] at h
    rw [List.map_cons,Pulses,h.1,extend_hold]
    exact ⟨rfl,ih (s := (roll top y).value) h.2⟩

def blocks (rs : List (Strip d)) (vs : List (Bus d)) :=
  vs.flatMap fun v => rs.map (List.cons (true,v))

/-- Remaining blocks from digit k up through the common maximum p.
Every nonfinal block restarts the suffix at zero with digit k+1. -/
theorem pulses_blocks (xs : Strip d) (fit : p < 2^d)
    (h : Pulses (digits d p) rs (false,xs) (true,xs))
    (n k : ℕ) (last : k+n = p) :
    Pulses (digits d p)
      (blocks rs (List.ofFn (fun i : Fin (n+1) => digits d (k+i.val))))
      (false,(true,digits d k)::xs) (true,(true,digits d 0)::xs) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.add_zero] at last
    subst k
    have one := pulses_extend (true,digits d p) h
    rw [extend_hold] at one
    simp only [extendPhase,wheel_wrap] at one
    simpa [blocks,List.ofFn_succ] using one
  | succ n ih =>
    have first := pulses_extend (true,digits d k) h
    rw [extend_hold] at first
    simp only [extendPhase,wheel_tick (by omega : k < p) fit] at first
    have rest := ih (k+1) (by omega)
    have eq : (fun i : Fin (n+1) => digits d (k+i.succ.val)) =
        (fun i => digits d (k+1+i.val)) := by
      funext i
      rw [Fin.val_succ,show k+(i.val+1) = k+1+i.val by omega]
    rw [blocks,List.ofFn_succ,List.flatMap_cons,eq,Fin.val_zero,Nat.add_zero]
    exact pulses_append first rest

theorem pulses_cycle (xs : Strip d) (fit : p < 2^d)
    (h : Pulses (digits d p) rs (false,xs) (true,xs)) :
    Pulses (digits d p)
      (blocks rs (List.ofFn (fun i : Fin (p+1) => digits d i.val)))
      (false,(true,digits d 0)::xs) (true,(true,digits d 0)::xs) := by
  simpa only [Nat.zero_add] using pulses_blocks xs fit h p 0 (Nat.zero_add p)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pulses_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pulses_extend
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pulses_blocks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.pulses_cycle
