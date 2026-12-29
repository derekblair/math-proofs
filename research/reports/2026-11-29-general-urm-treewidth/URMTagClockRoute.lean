import URMTagClockControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
open Forest.TableTape
open Forest.Stream.Returns (Head)
open Sequential.Serial.Ribbon.Spindle (cells)
variable {d : ℕ}

theorem inner_walk (n : ℕ) (fit : n < 2^d) (k x y : Bus d) (s : List Bool) (p : ℕ) :
    let z := row (digits d n) x y s p
    Walk ⟨.inner k x (digits d n) y,s,p⟩ (n+1) ⟨.outer k (up x),z.1,z.2+price d⟩ := by
  dsimp only
  refine Walk.next (by simp) ?_
  induction n generalizing y s p with
  | zero =>
    rw [row]
    simp only [step,down_zero,Bool.false_eq_true,if_false,dif_neg (show ¬ False by simp)]
    exact .idle _
  | succ n ih =>
    rw [row]
    simp only [step,down_succ fit,if_pos (rfl : true = true),dif_pos (rfl : true = true)]
    exact .next (by simp) (ih (by omega) _ _ _)

theorem outer_walk (n : ℕ) (fit : n < 2^d) (x : Bus d) (s : List Bool) (p : ℕ) :
    let z := rows (digits d n) x s p
    Walk ⟨.outer (digits d n) x,s,p⟩ (count n+2*n+1) ⟨.stopped,z.1,z.2⟩ := by
  dsimp only
  induction n generalizing x s p with
  | zero =>
    refine Walk.next (by simp) ?_
    rw [rows]
    simp only [step,down_zero,Bool.false_eq_true,if_false,dif_neg (show ¬ False by simp),count,mul_zero,add_zero]
    exact .idle _
  | succ n ih =>
    refine Walk.next (by simp) ?_
    rw [rows]
    simp only [step,down_succ fit,if_pos (rfl : true = true),dif_pos (rfl : true = true)]
    rw [show count (n+1)+2*(n+1) = (n+1+1)+(count n+2*n+1) by rw [count]; omega]
    exact (inner_walk (n+1) fit (digits d n) x x s (p+price d+1)).join
      (ih (by omega) (up x) _ _)

def Route (d q : ℕ) (w : Head) : Prop :=
  let z := (supply d w).2
  let first : Cursor d := ⟨.outer (Preorder.name d w).1 (digits d 0),[],3*d⟩
  let last : Cursor d := ⟨.stopped,z.1,z.2⟩
  Walk first (count q+2*q+1) last ∧
    ∀ (u : Cursor d) (i : ℕ), Walk first i u →
      i ≤ count q+2*q+1 ∧
      u.bits.length ≤ z.1.length ∧ u.paid ≤ z.2 ∧
      ∀ h k, Motion.Path h k (Motion.fresh u.bits) → cells h ≤ z.1.length

theorem route (q : ℕ) (fit : q < 2^d) (w : Head) (eq : w.live = List.ofFn (digits d q)) :
    Route d q w := by
  have read : (Preorder.name d w).1 = digits d q := by
    obtain ⟨l,f⟩ := w
    change l = _ at eq
    subst l
    have e := Preorder.name_eq (digits d q) [] f
    rw [List.append_nil] at e
    rw [e]
  unfold Route
  intro z first last
  have run : Walk first (count q+2*q+1) last := by
    simp only [first,last,z,supply,read]
    exact outer_walk q fit (digits d 0) [] (3*d)
  refine ⟨run,?_⟩
  · intro u i part
    obtain ⟨j,rest,len⟩ := run.suffix rfl part
    obtain ⟨k,h,p⟩ := rest.moves
    have size : u.bits.length ≤ z.1.length := by
      simpa only [cells,Motion.fresh,List.length_nil,add_zero,last] using h.grows
    refine ⟨by omega,size,(Nat.le_add_right _ _).trans p,?_⟩
    intro a l cut
    apply cut.grows.trans
    simpa only [cells,Motion.fresh,List.length_nil,add_zero] using size

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.inner_walk
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.outer_walk
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.route
