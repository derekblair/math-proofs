import URMPostorderMux

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w n : ℕ} {α : Type}

abbrev Slot (b d w : ℕ) := Option (Item b d w)
abbrev Tape (b d w : ℕ) := List (Slot b d w)

def fill (n : ℕ) (xs : List α) := List.ofFn (padded n xs)

/-- Erasing vacant positions is a proof projection only. -/
def live (xs : List (Option α)) := xs.filterMap id

theorem fill_cons (n : ℕ) (x : α) (xs : List α) :
    fill (n+1) (x::xs) = some x :: fill n xs := by
  rw [fill,List.ofFn_succ]
  rfl

theorem fill_empty (n : ℕ) :
    fill (n+1) ([] : List α) = none :: fill n [] := by
  rw [fill,List.ofFn_succ]
  unfold fill padded
  simp

theorem live_fill {xs : List α} (h : xs.length ≤ n) : live (fill n xs) = xs := by
  induction n generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0),fill,live]
  | succ n ih =>
    cases xs with
    | nil =>
      rw [fill_empty]
      exact ih (by simp)
    | cons x xs =>
      rw [fill_cons]
      exact congrArg (List.cons x) (ih (Nat.le_of_succ_le_succ h))

def data (x : Slot b d w) : Item b d w := x.getD (0,0,fun _ => 0)

/-- The multiplier runs even on a vacant slot. Only the flag can
disable a result. Other bits of a disabled slot are immaterial. -/
def scaled (x y : Slot b d w) : Block (Slot b d w) :=
  let v := multiply (data x).2 (data y).2
  ⟨if x.isSome && y.isSome then some ((data y).1,v.bits) else none, v.gates+1⟩

def cross (x : Slot b d w) (ys : Block (Tape b d w)) : Block (Tape b d w) :=
  ⟨ys.bits.map fun y => (scaled x y).bits,
    ys.gates + (ys.bits.map fun y => (scaled x y).gates).sum⟩

def sweep (f : Address b → Block (Tape b d w)) : Tape b d w → Block (Tape b d w)
  | [] => ⟨[],0⟩
  | x::xs =>
    let a := cross x (f (data x).1)
    let r := sweep f xs
    ⟨a.bits ++ r.bits,a.gates+r.gates⟩

def productFee (b d w : ℕ) := mulFee d w (coeffBits b d) + 1

theorem sweep_size {f : Address b → Block (Tape b d w)} {p : ℕ}
    (cost : ∀ i, (f i).bits.length = n ∧ (f i).gates ≤ p) (xs : Tape b d w) :
    (sweep f xs).bits.length = xs.length*n ∧
    (sweep f xs).gates ≤ xs.length * (p + n*productFee b d w) := by
  induction xs with
  | nil => simp [sweep]
  | cons x xs ih =>
    let ys := f (data x).1
    obtain ⟨len,le⟩ := cost (data x).1
    have fee : (ys.bits.map fun y => (scaled x y).gates).sum ≤ n*productFee b d w := by
      calc
        _ ≤ (ys.bits.map fun _ => productFee b d w).sum := List.sum_le_sum fun y _ =>
          Nat.add_le_add_right (multiply_le (data x).2 (data y).2) 1
        _ = _ := by simp [ys,len]
    rw [sweep,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    constructor
    · simp only [cross,List.length_append,List.length_map,len,ih.1,add_comm]
    · rw [Nat.add_comm (xs.length * _)]
      exact Nat.add_le_add (Nat.add_le_add le fee) ih.2

variable (e : Book b)

theorem cross_live (x : Entry b) (ys : Block (Tape b d w)) (zs : File b)
    (h : live ys.bits = batch e d w zs) :
    live (cross (some (encode e d w x)) ys).bits = batch e d w (URMChoice.extend x.2 zs) := by
  let g := fun p : Item b d w => (p.1,(multiply (load d w (coeffBits b d) x.2) p.2).bits)
  have aux (s : Tape b d w) :
      live (s.map fun y => (scaled (some (encode e d w x)) y).bits) = (live s).map g := by
    induction s with
    | nil => rfl
    | cons y s ih =>
      cases y with
      | none => exact ih
      | some p => exact congrArg (List.cons (g p)) ih
  rw [cross,aux,h]
  simp only [batch,URMChoice.extend,List.map_map,Function.comp_def,g,encode,multiply_load]

theorem cross_none (ys : Block (Tape b d w)) : live (cross none ys).bits = [] := by
  simp [live,cross,scaled]

theorem sweep_live (xs : Tape b d w) (us : File b) (g : State b → File b)
    (f : Address b → Block (Tape b d w))
    (input : live xs = batch e d w us) (ok : Sound us)
    (h : ∀ u, Good u → live (f (e.addr u)).bits = batch e d w (g u)) :
    live (sweep f xs).bits = batch e d w (bindRows us g) := by
  induction xs generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons => simp [live,batch] at input
  | cons x xs ih =>
    rw [sweep]
    simp only [live,List.filterMap_append]
    cases x with
    | none =>
      rw [show (cross none (f (data (none : Slot b d w)).1)).bits.filterMap id = [] from
        cross_none _,List.nil_append]
      exact ih us input ok
    | some y =>
      cases us with
      | nil => simp [live,batch] at input
      | cons u us =>
        have pair : y = encode e d w u ∧ live xs = batch e d w us :=
          List.cons.inj input

        rw [pair.1]
        exact (congrArg₂ List.append (cross_live e u (f (e.addr u.1)) (g u.1) (h _ (ok u (by simp))))
          (ih us pair.2 (fun p hp => ok p (List.mem_cons_of_mem _ hp)))).trans
          (by simp only [batch,bindRows,List.flatMap_cons,List.map_append]; rfl)

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.fill_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.fill_empty
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.live_fill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.sweep_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cross_live
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.cross_none
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.sweep_live
