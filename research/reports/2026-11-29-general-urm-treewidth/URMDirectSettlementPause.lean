import URMSpoolExtent

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
open Returns (Head putBit putPair)

/-- Sample the two physical heads after at most j marker tests in
drive. Further observations after the stop keep the terminal pair. -/
def pauseTransfer (mode : Mode) : ℕ → Head → Head → Head × Head
  | 0, p, q => (p,q)
  | _+1, ⟨[],f⟩, q => (⟨[],f⟩,q)
  | _+1, ⟨false::xs,f⟩, q => (⟨xs,false::f⟩,q)
  | j+1, ⟨true::xs,f⟩, q =>
    match mode with
    | .unary => pauseTransfer mode j ⟨xs,true::f⟩ (putPair true true q)
    | .plain | .marked =>
      match xs with
      | [] => (⟨[],true::f⟩,q)
      | x::ys =>
        match mode with
        | .plain => pauseTransfer mode j ⟨ys,x::true::f⟩ (putBit x q)
        | _ => pauseTransfer mode j ⟨ys,x::true::f⟩ (putPair true x q)

def pairExtent (z : Head × Head) :=
  z.1.live.length + z.1.free.length + z.2.live.length + z.2.free.length

/-- Source reads retain old bits on the free side. Destination
growth is bounded by the final live length even with dirty tails. -/
theorem drive_room (mode : Mode) (i : ℕ) (p q : Head) (n : ℕ) {r : Halt}
    (ok : drive mode i p q n = some r) :
    q.live.length ≤ r.dst.live.length ∧ ∀ j,
      pairExtent (pauseTransfer mode j p q) ≤
        p.live.length + p.free.length + q.free.length + r.dst.live.length := by
  induction i generalizing p q n with
  | zero => cases ok
  | succ i ih =>
    obtain ⟨live,f⟩ := p
    cases live with
    | nil => cases ok
    | cons b l =>
      cases b with
      | false =>
        change some (Halt.mk ⟨l,false::f⟩ q (n+3)) = some r at ok
        cases ok
        refine ⟨le_rfl,?_⟩
        intro j
        cases j <;> simp only [pauseTransfer,pairExtent,List.length_cons] <;> omega
      | true =>
        cases mode with
        | unary =>
          obtain ⟨e,h⟩ := ih ⟨l,true::f⟩ (putPair true true q) (n+7) ok
          simp only [putPair,putBit,List.length_cons] at e
          refine ⟨by omega,?_⟩
          intro j
          cases j with
          | zero => simp only [pauseTransfer,pairExtent]; omega
          | succ j =>
            have step := h j
            simp only [pauseTransfer,putPair,putBit,List.length_tail,List.length_cons] at step ⊢
            omega
        | plain =>
          cases l with
          | nil => cases ok
          | cons x xs =>
            obtain ⟨e,h⟩ := ih ⟨xs,x::true::f⟩ (putBit x q) (n+7) ok
            simp only [putBit,List.length_cons] at e
            refine ⟨by omega,?_⟩
            intro j
            cases j with
            | zero => simp only [pauseTransfer,pairExtent]; omega
            | succ j =>
              have step := h j
              simp only [pauseTransfer,putBit,List.length_tail,List.length_cons] at step ⊢
              omega
        | marked =>
          cases l with
          | nil => cases ok
          | cons x xs =>
            obtain ⟨e,h⟩ := ih ⟨xs,x::true::f⟩ (putPair true x q) (n+9) ok
            simp only [putPair,putBit,List.length_cons] at e
            refine ⟨by omega,?_⟩
            intro j
            cases j with
            | zero => simp only [pauseTransfer,pairExtent]; omega
            | succ j =>
              have step := h j
              simp only [pauseTransfer,putPair,putBit,List.length_tail,List.length_cons] at step ⊢
              omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.drive_room
