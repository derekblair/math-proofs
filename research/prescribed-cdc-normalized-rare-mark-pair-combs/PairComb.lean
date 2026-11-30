import Std

namespace PairComb

-- States: b, a, ab, abb+, aab+, aab b+; the two counts are capped at two.
def counts : Fin 6 → Nat × Nat
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (1, 2)
  | 4 => (2, 1)
  | _ => (2, 2)

def profile : Fin 6 → List Nat
  | 0 => [0]
  | 1 => [1]
  | 2 => [2, 3]
  | 3 => [1, 2, 3]
  | 4 => [0, 2, 3]
  | _ => [0, 1, 2, 3]

def cycle (stem x : Nat) : Nat :=
  if x == 0 then 0 else (x + stem - 2) % 3 + 1

def push (s : Nat) (F : List Nat) := F.map (cycle s)

def join (F G : List Nat) : List Nat :=
  let products (A B : List Nat) := A.flatMap (fun x => B.map (fun y => x ^^^ y))
  products (push 2 F) (push 3 G) ++ products (push 3 F) (push 2 G)

def step (i j : Fin 6) : Fin 6 :=
  let a := min 2 ((counts i).1 + (counts j).1)
  let b := min 2 ((counts i).2 + (counts j).2)
  if a == 0 then 0 else if b == 0 then 1 else
    if a == 1 then if b == 1 then 2 else 3
    else if b == 1 then 4 else 5

def agrees (i j : Fin 6) (x : Fin 4) : Bool :=
  (join (profile i) (profile j)).contains x.val ==
    (profile (step i j)).contains x.val

theorem six_state_exact : ∀ i j : Fin 6, ∀ x : Fin 4, agrees i j x = true := by
  decide

theorem cap_counts_exact : ∀ i j : Fin 6,
    0 < ((counts i).1 + (counts j).1) →
    0 < ((counts i).2 + (counts j).2) →
    counts (step i j) =
      (min 2 ((counts i).1 + (counts j).1),
       min 2 ((counts i).2 + (counts j).2)) := by
  decide

theorem flag_all_loads : ∀ x : Fin 4, (profile 5).contains x.val = true := by decide

#print axioms six_state_exact
#print axioms cap_counts_exact
#print axioms flag_all_loads
end PairComb
