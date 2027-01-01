import URMPostorderGraphSpool

/-!
Consume a successful separator's two name files and the recovery bits.
The unary guess and width clock return intact. Both child files have
the boundary on top of the interior, ready for another separator call.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Fan
open Links (Tape)
open Scatter (Tag Mask Bank block)
variable {p : Nat}

inductive State where
  | turn (p : Nat) (s : Spool.State)
  | first (k : Nat) (rs : List Tag) (t : Tape) (s : Scatter.State)
  | last (k : Nat) (s : Scatter.State)
  deriving DecidableEq

def start (p k z : Nat) (g : Tape) (n : Nat) (i bits : Tape) :=
  State.turn p (Spool.start k z g n i bits)

def finish (p k : Nat) (b : Bank) := State.last k (Scatter.start p [] [] b)

def step : State → Option State
  | .turn p s => match Spool.step s with
    | some y => some (.turn p y)
    | none => match s.pc with
      | .done => some (.first s.k s.last s.b (Scatter.start p s.first s.a Scatter.blank))
      | _ => none
  | .first k rs t s => match Scatter.step s with
    | some y => some (.first k rs t y)
    | none => match s.pc,s.data with
      | .pick,[] => some (.last k (Scatter.start s.clock rs t s.out))
      | _,_ => none
  | .last k s => (Scatter.step s).map (.last k)

def credit : State → Nat
  | .turn p s => p+Spool.credit s+3
  | .first k rs t s => k+6*(rs.length+t.length)+Scatter.credit s+2
  | .last k s => k+Scatter.credit s+2

theorem conserve (s t : State) (e : step s = some t) : credit t ≤ credit s := by
  cases s with
  | turn p s =>
    rw [step] at e
    cases h : Spool.step s <;> rw [h] at e
    · dsimp only at e
      split at e
      · cases e
        simp only [credit,Spool.credit,Scatter.credit,Scatter.start,Scatter.blank,
          Scatter.empty,Scatter.Bank.cells,Scatter.File.cells,List.length_nil]
        omega
      · contradiction
    · cases e
      have := Spool.conserve _ _ h
      simp only [credit]; omega
  | first k rs u s =>
    rw [step] at e
    cases h : Scatter.step s <;> rw [h] at e
    · dsimp only at e
      split at e
      · cases e
        simp only [credit,Scatter.credit,Scatter.start]; omega
      · contradiction
    · cases e
      have := Scatter.conserve _ _ h
      simp only [credit]; omega
  | last k s =>
    rw [step] at e
    cases h : Scatter.step s <;> rw [h] at e
    · contradiction
    · cases e
      have := Scatter.conserve _ _ h
      simp only [credit]; omega

theorem halt (p k : Nat) (b : Bank) : step (finish p k b) = none := rfl

private theorem lift {α : Type} {f : α → Option α} {s t : α} {n : Nat}
    (r : Run f s n t) (i : α → State)
    (move : ∀ x y, f x = some y → step (i x) = some (i y)) :
    Run step (i s) n (i t) := by
  induction r with
  | nil => exact .nil _
  | next e _ ih => exact .next (move _ _ e) ih

def sides (h : Bool) (f : BitVec p → Bool × Bool) (x : BitVec p) :=
  (Spool.side h (f x)).mask

def cuts (f : BitVec p → Bool × Bool) (x : BitVec p) := (Spool.extra (f x)).mask

def result (Z B R : List (BitVec p)) (f : BitVec p → Bool × Bool) :=
  let b := block false R (sides false f) Scatter.blank
  let a := block true B (sides true f) b
  let c := block true (B++R) (cuts f) a
  block true Z (fun _ => Spool.all) c

def time (p k d n : Nat) := 3*k+d+d*p+9+(n+d)*(2*p+3)
def space (p k d : Nat) := p+4*k+8+12*(d+d*p)

private theorem retime {s t : State} {n m : Nat} (r : Run step s n t) (e : n = m) :
    Run step s m t := e ▸ r

private theorem bounded {s t : State} {n b : Nat} (r : Run step s n t) (h : credit s ≤ b) :
    Span step credit b s n t := by
  induction r with
  | nil => exact .stop h
  | next e _ ih => exact .next h e (ih (Nat.le_trans (conserve _ _ e) h))

set_option maxHeartbeats 800000 in
theorem pass (k : Nat) (Z B R : List (BitVec p)) (f : BitVec p → Bool × Bool)
    (len : B.length+Z.length = 3*k+1) :
    let V := B++R
    let d := Z.length+V.length
    Span step credit (space p k d)
      (start p k Z.length (Dict.file Z) V.length (Dict.file V) (V.map f))
      (time p k d V.length) (finish p k (result Z B R f)) := by
  let V := B++R
  let a := block false R (sides false f) Scatter.blank
  let b := block true B (sides true f) a
  let c := block true V (cuts f) b
  let rs := ((V.map f).map Spool.extra).reverse ++ List.replicate Z.length Spool.cut
  let t := (Dict.file V).reverse ++ (Dict.file Z).reverse
  have init := Spool.pass (Dict.file Z) (Dict.file V) k Z.length (B.map f) (R.map f)
    (by simpa using len)
  rw [List.length_map,List.length_map,← List.length_append,← List.map_append] at init
  have pre := lift init (State.turn p) (by intro x y e; simp only [step,e])
  have i := Scatter.scan false R (sides false f)
    ((B.map f).map (Spool.side true)).reverse (Dict.file B).reverse Scatter.blank
  have j := Scatter.scan true B (sides true f) [] [] a
  rw [List.append_nil,List.append_nil] at j
  have g : (Dict.file V).reverse = (Dict.file R).reverse ++ (Dict.file B).reverse := by
    simp only [V,Dict.file,List.flatMap_append,List.reverse_append]
  have u := Scatter.scan true V (cuts f) (List.replicate Z.length Spool.cut)
    (Dict.file Z).reverse b
  have v := Scatter.scan true Z (fun _ => Spool.all) [] [] c
  have tags : (Z.map fun _ => Tag.mk true Spool.all).reverse =
      List.replicate Z.length Spool.cut := by
    simp [List.map_const',Spool.cut]
  rw [List.append_nil,List.append_nil,tags] at v
  have endRun := lift (u.append v) (State.last k) (by intro x y e; simp only [step,e,Option.map_some])
  have turnEq (h : Bool) (xs : List (BitVec p)) :
      (xs.map f).map (Spool.side h) = xs.map (fun x => Tag.mk h (sides h f x)) := by
    rw [List.map_map]; rfl
  have lastEq : (V.map f).map Spool.extra = V.map (fun x => Tag.mk true (cuts f x)) := by
    rw [List.map_map]; rfl
  rw [← turnEq] at j
  rw [← turnEq,← g] at i
  have mid := lift (i.append j) (State.first k rs t) (by intro x y e; simp only [step,e])
  rw [← lastEq] at endRun
  have tail := mid.append (Run.next (by rfl) endRun)
  have full := pre.append (Run.next (by rfl) tail)
  refine bounded (retime full ?_) ?_
  · simp only [time,Spool.time,Dict.length_file,List.length_append,V,Nat.add_mul]
    omega
  · simp only [start,credit,Spool.credit,Spool.start,space,List.length_nil,
      Dict.length_file,List.length_map,Nat.add_mul]
    omega

end URMBitRun.Graph.Fan

#print axioms URMBitRun.Graph.Fan.step
#print axioms URMBitRun.Graph.Fan.credit
#print axioms URMBitRun.Graph.Fan.conserve
#print axioms URMBitRun.Graph.Fan.halt
#print axioms URMBitRun.Graph.Fan.pass
