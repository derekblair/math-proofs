import Std

namespace Shaft

structure State where
  color : List Nat
  cut : List Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

def hue := [1,2,3]
def side := [0,1]
def allLoads := [0,1,2,3]

def bit (x y : Nat) : Nat := if x == y then 0 else 1

def cold (t : State) (a b : Nat) := t.color[(a-1)*3+b-1]!
def cd (t : State) (a b : Nat) := t.cut[a*2+b]!

def stepColor (t : State) (m a b : Nat) : Nat :=
  hue.foldl (fun z c => if c == b then z else
    allLoads.foldl (fun q l => if (cold t a c).testBit l then
      q ||| (1 <<< (if m == 1 then l ^^^ c ^^^ b else l)) else q) z) 0

def stepCut (t : State) (m a b : Nat) : Nat :=
  side.foldl (fun d c => min d (cd t a c + bit c m + bit c b)) 4

def step (t : State) (m : Nat) : State :=
  ⟨hue.flatMap (fun a => hue.map (fun b => stepColor t m a b)),
   side.flatMap (fun a => side.map (fun b => stepCut t m a b))⟩

def empty : State := ⟨[1,0,0,0,1,0,0,0,1],[0,1,1,0]⟩

def eval (w : List Nat) := w.foldl step empty

def count3 (b : Nat) : Bool :=
  ((allLoads.filter (fun j => b.testBit j)).length >= 3)

def narrow (t : State) : Bool := !(t.color.all count3)

def checked : List (List Nat × State) := [
  ([], ⟨[1, 0, 0, 0, 1, 0, 0, 0, 1], [0, 1, 1, 0]⟩),
  ([0], ⟨[0, 1, 1, 1, 0, 1, 1, 1, 0], [0, 1, 1, 1]⟩),
  ([1], ⟨[0, 8, 4, 8, 0, 2, 4, 2, 0], [1, 1, 1, 0]⟩),
  ([0, 0], ⟨[1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1, 1, 2]⟩),
  ([0, 1], ⟨[12, 2, 2, 4, 10, 4, 8, 8, 6], [1, 1, 2, 1]⟩),
  ([1, 0], ⟨[12, 4, 8, 2, 10, 8, 2, 4, 6], [1, 2, 1, 1]⟩),
  ([1, 1], ⟨[1, 8, 4, 8, 1, 2, 4, 2, 1], [2, 1, 1, 0]⟩),
  ([0, 0, 1], ⟨[12, 10, 6, 12, 10, 6, 12, 10, 6], [1, 1, 2, 2]⟩),
  ([0, 1, 0], ⟨[2, 14, 14, 14, 4, 14, 14, 14, 8], [1, 2, 2, 2]⟩),
  ([0, 1, 1], ⟨[12, 3, 3, 5, 10, 5, 9, 9, 6], [2, 1, 2, 1]⟩),
  ([1, 0, 0], ⟨[12, 12, 12, 10, 10, 10, 6, 6, 6], [1, 2, 1, 2]⟩),
  ([1, 0, 1], ⟨[2, 7, 11, 7, 4, 13, 11, 13, 8], [2, 2, 2, 1]⟩),
  ([1, 1, 0], ⟨[12, 5, 9, 3, 10, 9, 3, 5, 6], [2, 2, 1, 1]⟩),
  ([0, 0, 1, 0], ⟨[14, 14, 14, 14, 14, 14, 14, 14, 14], [1, 2, 2, 3]⟩),
  ([0, 0, 1, 1], ⟨[13, 11, 7, 13, 11, 7, 13, 11, 7], [2, 1, 3, 2]⟩),
  ([0, 1, 0, 1], ⟨[15, 13, 13, 11, 15, 11, 7, 7, 15], [2, 2, 3, 2]⟩),
  ([0, 1, 1, 0], ⟨[3, 15, 15, 15, 5, 15, 15, 15, 9], [2, 2, 2, 2]⟩),
  ([1, 0, 1, 0], ⟨[15, 11, 7, 13, 15, 7, 13, 11, 15], [2, 3, 2, 2]⟩),
  ([1, 0, 1, 1], ⟨[14, 7, 11, 7, 14, 13, 11, 13, 14], [3, 2, 2, 1]⟩),
  ([1, 1, 0, 0], ⟨[13, 13, 13, 11, 11, 11, 7, 7, 7], [2, 3, 1, 2]⟩),
  ([0, 0, 1, 0, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [2, 2, 3, 3]⟩),
  ([0, 1, 0, 1, 0], ⟨[13, 15, 15, 15, 11, 15, 15, 15, 7], [2, 3, 3, 3]⟩),
  ([0, 1, 0, 1, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 2, 3, 2]⟩),
  ([0, 1, 1, 0, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [2, 3, 2, 3]⟩),
  ([1, 0, 1, 0, 1], ⟨[13, 15, 15, 15, 11, 15, 15, 15, 7], [3, 3, 3, 2]⟩),
  ([1, 0, 1, 1, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 3, 2, 2]⟩),
  ([0, 0, 1, 0, 1, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [2, 3, 3, 4]⟩),
  ([0, 0, 1, 0, 1, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 2, 4, 3]⟩),
  ([0, 1, 0, 1, 0, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 3, 4, 3]⟩),
  ([0, 1, 0, 1, 1, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 3, 3, 3]⟩),
  ([1, 0, 1, 0, 1, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 4, 3, 3]⟩),
  ([1, 0, 1, 0, 1, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [4, 3, 3, 2]⟩),
  ([1, 0, 1, 1, 0, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 4, 2, 3]⟩),
  ([0, 0, 1, 0, 1, 0, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 3, 4, 4]⟩),
  ([0, 1, 0, 1, 0, 1, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 4, 4, 4]⟩),
  ([0, 1, 0, 1, 0, 1, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [4, 3, 4, 3]⟩),
  ([0, 1, 0, 1, 1, 0, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [3, 4, 3, 4]⟩),
  ([1, 0, 1, 0, 1, 0, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [4, 4, 4, 3]⟩),
  ([1, 0, 1, 0, 1, 1, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [4, 4, 3, 3]⟩),
  ([0, 0, 1, 0, 1, 0, 1, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [4, 3, 4, 4]⟩),
  ([0, 1, 0, 1, 0, 1, 0, 1], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [4, 4, 4, 4]⟩),
  ([1, 0, 1, 0, 1, 1, 0, 0], ⟨[15, 15, 15, 15, 15, 15, 15, 15, 15], [4, 4, 3, 4]⟩)
]

def catalogue : List State := checked.map Prod.snd

theorem witness_exact :
    checked.all (fun (w,t) => eval w == t) = true := by decide

theorem closed_under_both_steps : catalogue.all
    (fun t => catalogue.contains (step t 0) && catalogue.contains (step t 1)) = true := by decide

theorem narrow_witness_length :
    checked.all (fun (w,t) => !narrow t || decide (w.length ≤ 4)) = true := by decide

theorem exact_counts :
    catalogue.length = 42 ∧
      (catalogue.filter narrow).length = 14 ∧ catalogue.contains empty = true := by decide

def bp (b : Bool) : Nat := if b then 1 else 0

theorem every_binary_walk (bs : List Bool) (s : State) (hs : s ∈ catalogue) :
    bs.foldl (fun x b => step x (bp b)) s ∈ catalogue := by
  induction bs generalizing s with
  | nil => simpa using hs
  | cons b tail ih =>
    have h := List.all_eq_true.mp closed_under_both_steps s hs
    have h0 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1
    have h1 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).2
    cases b
    · simpa [bp] using ih (step s 0) h0
    · simpa [bp] using ih (step s 1) h1

theorem actual_walk_in_catalogue (bs : List Bool) :
    bs.foldl (fun x b => step x (bp b)) empty ∈ catalogue :=
  every_binary_walk bs empty (List.contains_iff_mem.mp exact_counts.2.2)

theorem short_narrow_representative (s : State) (hs : s ∈ catalogue)
    (hn : narrow s = true) :
    ∃ w : List Nat, w.length ≤ 4 ∧ eval w = s := by
  obtain ⟨⟨w,t⟩, ht, heq⟩ := List.mem_map.mp hs
  change t = s at heq
  subst t
  have hL := List.all_eq_true.mp narrow_witness_length (w,s) ht
  have hC := List.all_eq_true.mp witness_exact (w,s) ht
  exact ⟨w, by simpa [hn] using hL, eq_of_beq hC⟩


example : 2*(11 + 10 + 2 + 8*4 + 11*2) - 2 = 152 := by decide
#print axioms witness_exact
#print axioms closed_under_both_steps
#print axioms narrow_witness_length
#print axioms exact_counts
#print axioms actual_walk_in_catalogue
#print axioms short_narrow_representative
end Shaft
