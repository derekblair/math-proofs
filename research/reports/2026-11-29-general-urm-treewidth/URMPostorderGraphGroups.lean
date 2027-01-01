import URMPostorderGraphOwners

/-!
All transitions following a successful bag search. Keep the old
packet fields parked throughout. Only the ownership tape is extra
at return. Every unit in the size estimates reserves three bits.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Groups
open URMSeparator
open Trial (Word)
variable {p w : Nat}

inductive State where
  | restore (s : Restore.State)
  | cover (a : First.Park) (s : Coverage.State)
  | claim (a : First.Park) (k : Nat) (x y : Word) (s : Claim.State)
  | done (r : Release.State) (o : Mask.Tape)

def step : State → Option State
  | .restore s => match Restore.step s with
    | some u => some (.restore u)
    | none => match s.pc with
      | .done x y => some (.cover s.park (Coverage.start ⟨s.rows,s.width,x,y⟩ s.out []))
      | _ => none
  | .cover a s => match Coverage.step s with
    | some u => some (.cover a u)
    | none => match s with
      | .read c (⟨0,[]⟩,[]) o => some (.claim a c.clock c.x c.y (.seed c.m [] o))
      | _ => none
  | .claim a k x y s => match Claim.step s with
    | some u => some (.claim a k x y u)
    | none => match s with
      | .done m o => some (.done ⟨a.tail,[],k,0,a.width,m,a.stride,
          x,y,a.required,a.allowed,a.score⟩ o)
      | _ => none
  | .done .. => none

def cells : State → Nat
  | .restore s => s.park.cells+4*s.width+s.rows+2*s.out.length+Restore.size s.pc+11
  | .cover a s => a.cells+Coverage.cells s+1
  | .claim a k x y s => a.cells+k+x.length+y.length+Claim.cells s+1
  | .done r o => Release.cells r+o.length+1

theorem growth (s t : State) (e : step s = some t) : cells t ≤ cells s+1 := by
  cases s with
  | done => contradiction
  | restore s =>
    simp only [step] at e
    split at e
    · rename_i v h
      obtain ⟨u,r,rfl⟩ := Option.map_eq_some_iff.mp h
      cases e
      have := Restore.conserve _ _ r
      simp only [cells]; omega
    · split at e
      · rename_i x y h
        cases e
        simp only [cells,h,Restore.size,Coverage.start,Coverage.cells,Coverage.Bank.cells,
          Frame.empty,List.length_nil]; omega
      · contradiction
  | cover a s =>
    simp only [step] at e
    split at e
    · rename_i v h
      cases e
      have := Coverage.growth _ _ h
      simp only [cells]; omega
    · split at e
      · rename_i c o h
        cases e
        simp only [cells,h,Coverage.cells,Coverage.Bank.cells,Claim.cells,List.length_nil]; omega
      · contradiction
  | claim a k x y s =>
    simp only [step] at e
    split at e
    · rename_i v h
      cases e
      simp only [cells,Claim.conserve _ _ h]; omega
    · split at e
      · rename_i m o h
        cases e
        simp only [cells,h,Release.cells,Claim.cells,First.Park.cells,Columns.bits,List.length_nil]
        omega
      · contradiction

def start (es : List (Row p w)) (tail : Word) (j : Nat) (o : Frame.Stack) :=
  State.restore (Restore.start (First.parked es tail) (Descent.context es j)
    (Frame.item (Labels.labels es)) o)

def finish (es : List (Row p w)) (tail : Word) :=
  State.done (Release.start es tail) (Owners.output es)

def time (j d m p L : Nat) :=
  Restore.time j d m p + L*Coverage.rate m p L + Claim.time m L + 3

theorem count {d : Bags} {s t : Frame.Stack} (h : Traversal.Written p d s t) :
    s.length+Claim.count d ≤ t.length := by
  induction h with
  | leaf => rw [Frame.length,Claim.count,Claim.count]; omega
  | fork _ _ _ _ il ir =>
    rw [Frame.length] at il
    rw [Claim.count]; omega

private theorem restore {s t : Restore.State} {n : Nat} (r : Run Restore.step s n t) :
    Run step (.restore s) n (.restore t) := by
  induction r with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [step,e]) ih

private theorem cover (a : First.Park) {s t : Coverage.State} {n : Nat}
    (r : Run Coverage.step s n t) : Run step (.cover a s) n (.cover a t) := by
  induction r with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [step,e]) ih

private theorem claim (a : First.Park) (k : Nat) (x y : Word) {s t : Claim.State} {n : Nat}
    (r : Run Claim.step s n t) : Run step (.claim a k x y s) n (.claim a k x y t) := by
  induction r with
  | nil => exact .nil _
  | next e _ ih => exact .next (by simp only [step,e]) ih

theorem pass (es : List (Row p w)) (tail : Word) (j L : Nat) {o : Frame.Stack}
    (h : Traversal.Written p (Owners.bags es) [] o) (le : o.length ≤ L) :
    ∃ n, n ≤ time j (Labels.labels es).length es.length p L ∧
      Run step (start es tail j o) n (finish es tail) := by
  have r := restore (Restore.pass es tail j o).run
  obtain ⟨i,b,u⟩ := Coverage.pass es h [] L le
  let a := First.parked es tail
  have c := cover a u
  have z := claim a p (columns es).x (columns es).y (Claim.pass es (Owners.bags es))
  have k := count h
  simp only [List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.zero_add] at k b
  have l := Nat.le_trans b (Nat.mul_le_mul_right _ le)
  have v := Nat.mul_le_mul_right (2*es.length+3) (Nat.le_trans k le)
  refine ⟨_,?_,r.append (.next rfl (c.append (.next rfl (z.append (.one rfl)))))⟩
  unfold time Claim.time
  omega

end URMBitRun.Graph.Groups

#print axioms URMBitRun.Graph.Groups.step
#print axioms URMBitRun.Graph.Groups.growth
#print axioms URMBitRun.Graph.Groups.count
#print axioms URMBitRun.Graph.Groups.pass
