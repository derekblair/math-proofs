from pathlib import Path
h=Path(__file__).parent
W=[list(map(int,w)) for w in (h/'WORDS.txt').read_text().splitlines()]
print((h/'ShaftHead').read_text())
print('def words : List (List Nat) :='+str(W))
print('''
def states : List State := words.map eval
def closed : Bool :=
  states.all fun s => bits.all fun d => states.contains (step s d)
def narrowBounds : Bool :=
  words.all fun w => (full (eval w) || w.length <= 5) &&
                     (fullScalar (eval w) || w.length <= 4)
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
def runWords : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, bit => (runWords n (1-bit)).flatMap fun w => [bit :: w, bit :: bit :: w]
def clippedRuns (n : Nat) : List (List Nat) := runWords n 0 ++ runWords n 1
theorem scalar_every_four_runs :
  (clippedRuns 4).all (fun w => fullScalar (eval w)) = true := by decide
theorem vector_every_six_runs :
  (clippedRuns 6).all (fun w => full (eval w)) = true := by decide
theorem sharp_three_scalar_and_five_vector :
  fullScalar (eval [0,1,0]) = false ∧ full (eval [0,1,0,1,0]) = false := by decide
theorem closed_exact : closed = true := by decide
theorem narrow_bounds : narrowBounds = true := by decide
theorem state_count : states.eraseDups.length = 42 := by decide
theorem complete_count :
  (states.filter full).length = 20 ∧ (states.filter fullScalar).length = 28 := by decide
#print axioms closed_exact
#print axioms narrow_bounds
#print axioms state_count
#print axioms complete_count
end RareShaft''')
