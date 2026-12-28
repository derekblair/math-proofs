import URMAlignRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
open KeyBits Routing
open Sequential.HeadTape (restore restore_eq)
open Sequential.Serial.Memory.Frame (marks marks_succ marks_push)

structure Tap where
  active : Bool
  covered : Bool
  mask : List Bool
  index : List Bool
  rest : List Bool
  work : ℕ

/-- After the addressed slot, finish the two mask scans, emitting
only zeroes. Reserve fourteen per slot in both phases. -/
def pad : List Bool → List Bool → List Bool → ℕ → List Bool × ℕ
  | _::a, _::c, h, p => pad a c (false::h) (p+14)
  | _, _, h, p => Sequential.HeadTape.restore h [] (p+2)

/-- Read one allocator tag directly from its suffix. Each step
uses up to three tested pops, a branch and two pushes. Obtain
the mark stack for seeking the rank on the same pass. -/
def tap : List Bool → List Bool → List Bool → List Bool → List Bool → ℕ → Tap
  | _::a, _::c, true::xs, h, t, p => tap a c xs (false::h) (true::t) (p+14)
  | u::a, v::c, false::xs, h, t, p =>
    let z := pad a c (true::h) (p+14)
    ⟨u,v,z.1,t,xs,z.2⟩
  | _, _, xs, h, t, p => ⟨false,false,h,t,xs,p+14⟩

variable {b : ℕ}

theorem pad_eq (a c : Bus b) (h : List Bool) (p : ℕ) :
    pad (List.ofFn a) (List.ofFn c) h p =
      (h.reverse ++ List.ofFn (fun _ : Fin b => false),p+19*b+5*h.length+3) := by
  induction b generalizing h p with
  | zero => simp [pad,restore_eq] <;> omega
  | succ b ih =>
    simp only [List.ofFn_succ,pad,ih,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons]
    congr 1 <;> omega

theorem tap_eq (a c : Bus b) (i : Fin b) (s h t : List Bool) (p : ℕ) :
    tap (List.ofFn a) (List.ofFn c) (tag i.val s) h t p =
      ⟨a i,c i,h.reverse ++ List.ofFn (hot i),marks i.val ++ t,s,p+19*b+5*h.length+3⟩ := by
  induction b generalizing h t p with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    cases i using Fin.cases
    · have tail : (fun j : Fin b => hot (0 : Fin (b+1)) j.succ) = fun _ => false := by
        funext j
        simp [hot]
      have hit : hot (0 : Fin (b+1)) 0 = true := by simp [hot]
      simp only [List.ofFn_succ,Fin.val_zero,tag,tap,pad_eq,List.reverse_cons,
        List.append_assoc,List.singleton_append,List.length_cons,hit,tail,
        show marks 0 = [] from rfl,List.nil_append]
      congr 1 <;> omega
    · rename_i i
      have tail : (fun j : Fin b => hot i.succ j.succ) = hot i := by
        funext j
        simp [hot]
      have miss : hot i.succ 0 = false := by simp [hot]
      simp only [List.ofFn_succ,Fin.val_succ,tag,tap,ih,List.reverse_cons,
        List.append_assoc,List.singleton_append,List.length_cons,miss,tail,
        marks_succ,marks_push,List.cons_append]
      congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.pad_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Wire.tap_eq
