import Lean
namespace FiveMarkKernel
abbrev Word := List Nat
abbrev State := Nat × Nat

def step (a : Nat) (s : State) : List State :=
  ([1,2,3].filter (· != s.1)).map
    (fun d => (d, s.2 ^^^ ((s.1 ^^^ d) <<< (2*a))))

def colors (w : Word) : List State :=
  w.foldl (fun s a => s.flatMap (step a)) [(1,0)]

def extendsColors (old new : Word) : Bool :=
  let r := colors old
  (colors new).all r.contains

def rules : List (Word × Word) := [
  ([0, 1, 2, 0], [2, 1]),
  ([0, 1, 2, 3, 0, 1], [2, 3]),
  ([0, 1, 2, 3, 0, 2], [1, 3]),
  ([0, 1, 2, 3, 0, 4, 1, 2], [3, 4]),
  ([0, 1, 2, 3, 0, 4, 1, 3], [1, 2, 4]),
  ([0, 1, 2, 3, 0, 4, 2, 1], [3, 4]),
  ([0, 1, 2, 3, 0, 4, 2, 3], [1, 4]),
  ([0, 1, 2, 3, 0, 4, 3], [4, 1, 2]),
  ([0, 1, 2, 3, 1], [0, 3, 2]),
  ([0, 1, 2, 3, 4, 0, 1], [2, 3, 4]),
  ([0, 1, 2, 3, 4, 0, 2, 1], [3, 4]),
  ([0, 1, 2, 3, 4, 0, 2, 3], [1, 4]),
  ([0, 1, 2, 3, 4, 0, 2, 4], [1, 3]),
  ([0, 1, 2, 3, 4, 0, 3], [2, 1, 4]),
  ([0, 1, 2, 3, 4, 1, 0], [2, 3, 4]),
  ([0, 1, 2, 3, 4, 1, 2], [0, 3, 4]),
  ([0, 1, 2, 3, 4, 1, 3], [0, 2, 4])
]

set_option maxHeartbeats 2500000 in
theorem literal_rules_sound : rules.all (fun (s,t) => t.length < s.length && extendsColors s t) = true := by decide

def norm (w : Word) : Word :=
  let letters := w.foldl (fun (xs : Word) x => if xs.contains x then xs else xs ++ [x]) []
  w.map (fun x => letters.idxOf x)

def parities (w : Word) : List Nat :=
  w.foldr (fun a p => ((p.headD 0) ^^^ (1 <<< a)) :: p) [0]

/-- Can only prune on the latest suffix, since all old words survived. -/
def passes (w : Word) : Bool :=
  let Q := parities w
  !(Q.take (w.length-1)).any (fun p => [0,1,2,4,8,16].contains p) &&
  !(List.range w.length).any (fun i => rules.any (fun r => r.1 == norm (w.drop i)))

def extend (ws : List Word) : List Word := ws.flatMap (fun w =>
  ((List.range 5).map (fun i => w ++ [i])).filter (fun v => norm v == v && passes v))

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => extend (words n)

theorem normalized_gap_counts :
    (List.range 9).map (fun i => (words i).length) = [1,1,1,1,1,2,3,3,0] := by decide

#print axioms FiveMarkKernel.literal_rules_sound
#print axioms FiveMarkKernel.normalized_gap_counts
end FiveMarkKernel
