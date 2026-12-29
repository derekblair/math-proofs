import URMHeaderPath

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
open Returns (Head putBit)
open KeyBits (tag)

theorem lift_half (b : Bool) (a : Head) {s t : Source.Half.State}
    (moves : Source.Half.Route s t) {u : Point} (tail : Path (.half b a t) u) :
    Path (.half b a s) u := by
  induction moves with
  | idle => exact tail
  | next e _ ih => exact .next (.half b a e) (ih tail)

theorem pop_stop (b : Bool) (x y a : Head) (p : ℕ) (s : List Bool)
    (h : y.live = tag 0 s) :
    Path (.peek b ⟨x,y,a,p⟩) (.done (orient b ⟨x,retire y,a,p+3⟩)) := by
  obtain ⟨l,f⟩ := y
  change l = tag 0 s at h
  subst l
  exact .next (.stop b x a s f p) (.idle _)

/-- Compiling the recursive equation needs only the direction bit.
There is no push on the change of roles and no return stack. -/
theorem roll_path (n : ℕ) (s : List Bool) (x y a : Head) (p : ℕ)
    (b : Bool) (hdr : x.live = tag n s) :
    Path (.load b ⟨x,y,a,p⟩) (.done (orient b (roll x y a p))) := by
  induction n using Nat.strong_induction_on generalizing s x y a p b with
  | h n ih =>
    obtain ⟨l,f⟩ := x
    change l = tag n s at hdr
    subst l
    let x : Head := ⟨tag n s,f⟩
    let z := divide x y p
    let d := putBit z.odd a
    obtain ⟨path,_,_,dst,_⟩ := division n s f y p
    refine .next (.load b x y a p) (lift_half b a path
      (.next (.emit b z.odd z.src z.dst a z.paid) ?_))
    have nextBit : more z.dst.live = true ↔ n/2 ≠ 0 := by
      rw [show z.dst.live = tag (n/2) y.live from dst,test]
    by_cases last : n/2 = 0
    · have no : more z.dst.live ≠ true := fun yes => nextBit.mp yes last
      rw [roll_stop x y a p no]
      exact pop_stop b z.src z.dst d (z.paid+2) y.live (by rw [← last]; exact dst)
    · have tr := ih (n/2) (by omega) y.live z.dst z.src d (z.paid+3) (!b) dst
      rw [orient_swap] at tr
      rw [roll_more x y a p (nextBit.mpr last)]
      exact .next (.again b z.src z.dst d (z.paid+2) (nextBit.mpr last)) tr

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.lift_half
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.pop_stop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Header.roll_path
