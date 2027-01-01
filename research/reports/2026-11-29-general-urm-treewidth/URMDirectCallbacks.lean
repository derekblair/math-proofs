import URMDirectEngine

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
open Linker.Producer Dense
variable {t k m : ℕ} (a : Param (t+1)) (n : ℕ)

def beginNode (two : Bool) (z : Engine t k m) : Engine t k m :=
  {z with archive := arity true two z.archive}

def atLeaf (z : Engine t k m) : Engine t k m :=
  let w := (k+1)+(k+1)
  let f := emitFixed w n (m := m) (⟨0,0,initial (t+1)⟩,0,1)
  finish a .leaf {z with archive := arity false false z.archive}
    (fun v => ((f v,0),z.first,z.second)) f (fun _ => rfl) (leaf_ready (t+1) w n m)

def atOne (drop : Bool) (xs : List Bool) (z : Engine t k m) : Engine t k m :=
  match z.current with
  | none => z
  | some u =>
    let w := (k+1)+(k+1)
    let y := openTree u.label
    slot t xs z fun i rest eq =>
      if h : rest = [] then
        if drop then
          finish a (.drop i u.label) z
            (forgettingFrom w n m z.first z.second i y u.rows xs
              (eq.trans (congrArg (KeyBits.tag i.val) h)))
            (single u.rows (rows_good m y) (emitForget w n m i))
            (by intro v; rw [forgettingFrom_eq a] <;> rfl)
            (forget_ready w n m i y u.rows)
        else
          finish a (.add i u.label) z
            (adding a w n m z.first z.second i y u.rows)
            (single u.rows (rows_good m y) (emitAdd w n m i))
            (by intro v; rw [adding_eq] <;> rfl)
            (add_ready w n m i y u.rows)
      else z

/-- The first recovered segment contains two complete slot tags.
Hand that same segment to the reusable source in the guard loop. -/
def atEdge (xs words : List Bool) (z : Engine t k m) : Engine t k m :=
  match z.current with
  | none => z
  | some u =>
    let w := (k+1)+(k+1)
    let y := openTree u.label
    let e := endpoints k words
    let b := (orient k e.1 e.2).value
    slot t xs z fun i rest eq =>
      slot t rest z fun j tail same =>
        if h : tail = [] then
          have tags : xs = Wire.tags i j := by rw [eq,same,h] <;> rfl
          finish a (.edge i j e u.label) z
            (branchingFrom w n m z.first z.second i y u.rows j b xs tags)
            (single u.rows (rows_good m y) (decideEdge n m b i j))
            (by intro v; rw [branchingFrom_eq a] <;> rfl)
            (edge_ready n m b i j y u.rows)
        else z

def atLeft (z : Engine t k m) : Engine t k m :=
  match z.current with
  | none => z
  | some u =>
    let r := park z.first u.rows (rows_good m (openTree u.label)) z.stack
    ⟨z.archive,r.clock,z.second,u.label::z.labels,r.tape,
      by rw [r.stored,z.ok] <;> rfl,z.work+r.work,none⟩

def atRight (z : Engine t k m) : Engine t k m :=
  match z.current with
  | none => z
  | some u =>
    match h : z.labels with
    | [] => z
    | o::os =>
      let l := openTree o
      let r := openTree u.label
      let w := (k+1)+(k+1)
      let v := recover z.first (rows_good m l) (s := pending m os) z.stack
        (by rw [z.ok,h] <;> rfl)
      let next : Engine t k m :=
        ⟨z.archive,v.clock,z.second,os,v.rest,v.restored,z.work+v.work,none⟩
      finish a (.join o u.label) next
        (joining a w n m v.clock z.second l r v.rows u.rows)
        (cross v.rows u.rows (rows_good m l) (rows_good m r) (emitJoin w n m))
        (by intro x; rw [joining_eq] <;> rfl)
        (join_ready w n m l r v.rows u.rows)

def writer (k m : ℕ) : Ports (Engine t k m) :=
  ⟨beginNode false,beginNode true,atLeaf a n,atOne a n,atEdge a n,atLeft,atRight a n⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Control
