import URMTableOrder

namespace URMChoice.Postorder
variable {K R : Type}

def arity : Op K R → ℕ
  | .start _ => 0
  | .one _ => 1
  | .two _ _ => 2

/-- At a child boundary take one fixed-width frame from the front.
The width is shared, even for empty tables. -/
def pull (width : ℕ) (unpack : List Bool → Rows K R) :
    ℕ → List Bool → Stack K R × List Bool
  | 0, bs => ([],bs)
  | n+1, bs =>
    let rest := pull width unpack n (bs.drop width)
    (unpack (bs.take width) :: rest.1,rest.2)

variable {width cap : ℕ} {pack : Rows K R → List Bool} {unpack : List Bool → Rows K R}
  {valid test : Rows K R → Prop}

theorem pull_frames (fixed : ∀ xs, (pack xs).length = width)
    (decode : ∀ xs, valid xs → unpack (pack xs) = xs)
    (args : Stack K R) (suffix : List Bool) (ok : ∀ x ∈ args, valid x) :
    pull width unpack args.length (args.flatMap pack ++ suffix) = (args,suffix) := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,pull,
      List.drop_left' (fixed x),List.take_left' (fixed x),decode x (ok x (by simp)),
      ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]

variable [CommRing R] [DecidableEq K]

/-- The only persistent store between instructions here is a list of
bits. The caller supplies the conversions and the local callbacks. -/
def interpret (width : ℕ) (pack : Rows K R → List Bool) (unpack : List Bool → Rows K R) :
    List (Op K R) → List Bool → Option (List Bool)
  | [], bs => some bs
  | op :: ops, bs =>
    let arg := pull width unpack (arity op) bs
    (fire op arg.1).bind fun xs => interpret width pack unpack ops (pack (collect xs) ++ arg.2)

omit [DecidableEq K] in
theorem fire_arity {op : Op K R} {args : Stack K R} {xs : Rows K R}
    (h : fire op args = some xs) : arity op = args.length := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;>
    cases op with
    | start | one => simp_all [fire,arity]
    | two side g => cases side <;> simp_all [fire,arity]

theorem Run.interpret {p : List (Op K R)} {s t : Stack K R}
    (h : Run test cap p s t)
    (fixed : ∀ xs, (pack xs).length = width)
    (decode : ∀ xs, valid xs → unpack (pack xs) = xs)
    (push : ∀ xs, test xs → valid (collect xs))
    (ok : ∀ x ∈ s, valid x) :
    Postorder.interpret width pack unpack p (s.flatMap pack) = some (t.flatMap pack) ∧
      ∀ x ∈ t, valid x := by
  induction h with
  | halt => exact ⟨rfl,ok⟩
  | @step op args tail xs ops out reduce chk room next ih =>
    have ready : ∀ x ∈ args, valid x := fun x hx => ok x (List.mem_append_left _ hx)
    have after : ∀ x ∈ collect xs :: tail, valid x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact push xs chk
      · exact ok x (List.mem_append_right _ hx)
    rw [Postorder.interpret,List.flatMap_append,fire_arity reduce,
      pull_frames fixed decode args _ ready]
    simpa only [reduce,Option.bind_some,List.flatMap_cons] using ih after

end URMChoice.Postorder

#print axioms URMChoice.Postorder.pull_frames
#print axioms URMChoice.Postorder.interpret
#print axioms URMChoice.Postorder.fire_arity
#print axioms URMChoice.Postorder.Run.interpret
