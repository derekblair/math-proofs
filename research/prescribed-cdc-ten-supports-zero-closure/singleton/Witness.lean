namespace DegreeOneRare

def hues : List Nat := [1, 2, 3]
def hueFork (x : Nat) : List (Nat × Nat) :=
  hues.flatMap fun y => (hues.filter fun z => y != x && z != x && y != z).map fun z => (y,z)

inductive Menu where
| p2 | pn | pr | full
deriving DecidableEq

def options : Menu → Nat → List Nat
| .p2, x => hues.filter (· != x)
| .pn, _ => hues
| .pr, x => (0 :: hues).filter (· != x)
| .full, _ => 0 :: hues

def update (m : Menu) (rare : Bool) : Menu :=
  match m, rare with
  | .p2, false => .pn
  | .p2, true => .pr
  | .pn, false => .pn
  | .pr, true => .pr
  | _, _ => .full

def legal (m : Menu) (rare : Bool) (outer : Nat) : List Nat :=
  (hueFork outer).flatMap fun (a,b) =>
    (options m a).map fun z => z ^^^ (if rare then b else 0)

def check : Bool :=
  ([Menu.p2, .pn, .pr, .full]).all fun m =>
    [false,true].all fun rare =>
      hues.all fun outer =>
        (0 :: hues).all fun z =>
          (legal m rare outer).contains z == (options (update m rare) outer).contains z

theorem exact_menu : check = true := by decide

example : 36 + 72 + 52 + 8 = (168 : Nat) := by decide
example : 280 + 6156 + 23544 + 11716 = (41696 : Nat) := by decide
example : 16 + 3908 + 78216 + 171452 = (253592 : Nat) := by decide
example : 41696 + 253592 = (295288 : Nat) := by decide

#print axioms exact_menu
end DegreeOneRare

example : 18120044 + 2 * 69276 = (18258596 : Nat) := by decide
example : 17150228 + 52896 + 62702 = (17265826 : Nat) := by decide

example : 44257262 + 2 * 57176 = (44371614 : Nat) := by decide
example : 43322101 + 50732 + 55194 = (43428027 : Nat) := by decide
