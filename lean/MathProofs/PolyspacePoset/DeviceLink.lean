import MathProofs.PolyspacePoset.DeviceRun

/-! Lift a dimension-independent transition table into the
interpreter. A producer budget is per request, including the
unique empty message for initialization. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

def linkedSpace (d : Device) (budget : ℕ → ℕ) (n : ℕ) :=
  allBits n + n + d.states + budget n*(d.width+5)+1

def linkedRate (budget : ℕ → ℕ) (n : ℕ) := rawRate n * (budget n+2)

variable {n : ℕ} {d : Device} {budget : ℕ → ℕ}

theorem linked_poly (d : Device) (g : Poly budget) : Poly (linkedSpace d budget) :=
  (((all_poly.add .var).add (.const d.states)).add (g.mul (.const (d.width+5)))).add (.const 1)

theorem link_rate_poly (g : Poly budget) : Poly (linkedRate budget) :=
  raw_poly.mul (g.add (.const 2))

theorem live_fits (s : State) (h : (runtime n).size s ≤ allBits n) :
    (linked d).size (.live (dimension n) s) ≤ linkedSpace d budget n := by
  change stateBits s ≤ _ at h
  simp only [linked,linkedBits,dimension,List.length_replicate,linkedSpace]
  omega

theorem bypass {s : State} (g : requestOf s = none) :
    linkedStep (d := d) (.live (dimension n) s) = .live (dimension n) ((runtime n).step s) := by
  simp only [linkedStep,g,runtime]
  cases s with
  | print => rfl
  | run h =>
    change port h = none at g
    simp only [stroke,g]

theorem start_device {s : Heads} {q : Strip} (h : port s = some q) :
    q.length+s.todo.tail.length*4+s.data.length*4+8 ≤ stateBits (.run s) := by
  rcases s with ⟨_|⟨o,t⟩,_|⟨j,w⟩,l,r,_|_⟩ <;> try contradiction
  all_goals cases o <;> try contradiction
  cases h
  simp only [stateBits,slots,List.length_cons,List.tail_cons,List.length_nil]
  omega

theorem run_request (g : Generates d budget) (s : Heads) (h : (runtime n).size (.run s) ≤ allBits n)
    (l : (runtime n).legal (.run s)) {q : Strip} (a : port s = some q) :
    Flight (linked d) (linkedSpace d budget n) (budget n+2)
      (.live (dimension n) (.run s)) (.live (dimension n) ((runtime n).step (.run s))) := by
  obtain ⟨i,hi,e,dim,_,_,out⟩ := g.2 n q (l q a)
  let z := engineStart d (dimension n) q
  have j : 4*(s.todo.tail.length+s.data.length)+engineBits z+i*(d.width+5)+9 ≤
      linkedSpace d budget n := by
    have := start_device a
    have m := Nat.mul_le_mul_right (d.width+5) hi
    change stateBits (.run s) ≤ allBits n at h
    rw [linkedSpace,show engineBits z = _ from engine_start_size d (dimension n) q,
      dimension,List.length_replicate]
    omega
  have f : Flight (linked d) (linkedSpace d budget n) 1 (.live (dimension n) (.run s))
      (.busy s.todo.tail s.data z) := by
    refine Flight.one (live_fits _ h) trivial ?_ ?_
    · simp only [linked,linkedStep,requestOf,a,z]
    · simp only [linked,linkedBits]
      omega
  have y := finish_device j e
  dsimp only at y
  unfold z at y
  rw [dim,out] at y
  simp only [runtime,stroke,a]
  exact (f.trans y).more (by omega)

theorem link_step (g : Generates d budget) (s : State) (h : (runtime n).size s ≤ allBits n)
    (l : (runtime n).legal s) (b : (runtime n).size ((runtime n).step s) ≤ allBits n) :
    Flight (linked d) (linkedSpace d budget n) (budget n+2)
      (.live (dimension n) s) (.live (dimension n) ((runtime n).step s)) := by
  cases a : requestOf s with
  | none => exact (Flight.one (live_fits _ h) trivial (bypass a) (live_fits _ b)).more (by omega)
  | some q =>
    cases s with
    | print => contradiction
    | run s => exact run_request g s h l a

end PolyspacePoset.Store.Physical
