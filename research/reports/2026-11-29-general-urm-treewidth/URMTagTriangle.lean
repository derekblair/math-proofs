import URMTagOuter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
open Forest.TableTape
variable {d : ℕ}

/-- The remaining costs of the two initially empty heads disappear
after the first outer test. The right endpoint has already served as
a turn tape for the header. -/
theorem triangle_run (n : ℕ) (fit : n < 2^d) (x : Bus d) (f k g s : List Bool)
    (hf : f.length ≤ d) (hk : k.length = d) (hg : g.length ≤ d) :
    ∃ z es, Steps d (outside (digits d n) x f k g s) (count n+2*n+1) z es ∧
      full d (rows (digits d n) x s 0).1 z ∧
      Bill es (loopWork d n) (((d-g.length)+(d-f.length))+count n*(d+d)) := by
  induction n generalizing x f k g s with
  | zero =>
    obtain ⟨z,a,h,hz,p⟩ := finish_rows (digits d 0) x f k g s hf hk hg (down_zero d)
    have run := Steps.next (by simp [outside]) h (.idle _)
    rw [List.append_nil] at run
    rw [rows]
    simp only [down_zero,Bool.false_eq_true,if_false,dif_neg (show ¬ False by simp),
      loopWork,count,zero_mul,mul_zero,zero_add,add_zero]
    exact ⟨z,a,run,hz,p⟩
  | succ n ih =>
    have pass := down_succ fit
    have more : (down (digits d (n+1))).value.2 = true := congrArg Prod.snd pass
    obtain ⟨a,h,p⟩ := start_row (digits d (n+1)) x f k g s hf hk hg more
    rw [pass] at h
    obtain ⟨f',k',g',b,u,lf,lk,lg,q⟩ :=
      one_row (n+1) fit (digits d n) x x (List.ofFn x) s List.length_ofFn
    have small : n < 2^d := by omega
    let dst := (row (digits d (n+1)) x x s 0).1
    obtain ⟨z,c,v,hz,r⟩ := ih small (up x) f' k' g' dst lf.le lk lg.le
    have run := Steps.next (by simp [outside]) h (u.join v)
    refine ⟨z,a ++ (b ++ c),?_,?_,(p.join (q.join r)).adjust (loop_succ d n) ?_⟩
    · rw [show count (n+1)+2*(n+1) = (n+1+1)+(count n+2*n+1) by rw [count]; omega]
      exact run
    · rw [rows]
      simp only [dif_pos more,if_pos more]
      simp only [pass,row_eq (n+1) fit,rows_eq n small]
      simp only [dst,row_eq (n+1) fit,rows_eq n small] at hz
      exact hz
    · rw [lg,lf,Nat.sub_self,count]
      ring

def totalWork (d q : ℕ) := 10*d + loopWork d q

/-- The difference is nonnegative even with no pair and one
final failed decrement. The fixed width must be positive. -/
theorem saving (d q : ℕ) (pos : 0 < d) :
    totalWork d q + (d+9) + count q*(20*d+18) + q*(30*d+27) =
      2*(count q*(d+d))+q*(5*d)+excess d q (count q) := by
  have fee : CounterTape.extraCost d = 26*d+10 := by
    cases d with
    | zero => omega
    | succ n => rfl
  unfold totalWork loopWork excess price
  rw [fee]
  ring

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.triangle_run
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Preorder.EdgeTape.TagClock.Tapes.saving
