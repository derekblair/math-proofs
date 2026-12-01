import Lean

namespace GoldGreedyCounterexample

def allowed (r : Nat → Nat → Bool) (xs : List Nat) (v : Nat) : Bool :=
  xs.all (fun u => !(r u v))

inductive Extension (r : Nat → Nat → Bool) : List Nat → List Nat → Prop where
  | empty : Extension r [] []
  | front {xs w : List Nat} {v : Nat} :
      v ∈ xs → allowed r xs v = true →
      Extension r (xs.erase v) w → Extension r xs (v :: w)

def generate (r : Nat → Nat → Bool) : Nat → List Nat → List (List Nat)
  | _, [] => [[]]
  | 0, _ :: _ => []
  | f+1, u :: xs => (u :: xs).flatMap fun v =>
    if allowed r (u::xs) v then (generate r f ((u::xs).erase v)).map (v :: ·) else []

theorem empty_extension (r : Nat → Nat → Bool) (w : List Nat) :
    w ∈ ([[]] : List (List Nat)) ↔ Extension r [] w := by
  constructor
  · intro h
    have e : w = [] := by simpa using h
    rw [e]
    exact .empty
  · intro h
    cases h with
    | empty => simp
    | front hv _ _ => simp at hv

theorem generate_exact (r : Nat → Nat → Bool) (f : Nat) (xs w : List Nat)
    (h : xs.length ≤ f) : w ∈ generate r f xs ↔ Extension r xs w := by
  induction f generalizing xs w with
  | zero =>
    cases xs with
    | nil => exact empty_extension r w
    | cons u xs => simp at h
  | succ f ih =>
    cases xs with
    | nil => exact empty_extension r w
    | cons u xs =>
      have hleft (v : Nat) (hv : v ∈ u :: xs) :
          ((u :: xs).erase v).length ≤ f := by
        rw [List.length_erase_of_mem hv]
        exact Nat.pred_le_pred h
      change w ∈ (u :: xs).flatMap (fun v => if allowed r (u::xs) v then
        (generate r f ((u::xs).erase v)).map (v :: ·) else []) ↔ Extension r (u::xs) w
      constructor
      · intro hm
        obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hm
        split at hm
        next ha =>
          obtain ⟨t, ht, eq⟩ := List.mem_map.mp hm
          rw [← eq]
          exact .front hv ha ((ih _ _ (hleft v hv)).mp ht)
        next => simp at hm
      · intro he
        cases he with
        | front hv ha hr =>
          apply List.mem_flatMap.mpr
          refine ⟨_, hv, ?_⟩
          simp only [ha, ite_true, List.mem_map]
          exact ⟨_, (ih _ _ (hleft _ hv)).mpr hr, rfl⟩

def masks : List Nat := [0,0,1,3,5,15,31,63,255,95,767,1023,4095,1791]
def carrier : List Nat := List.range 14
def rel (u v : Nat) : Bool := masks[v]!.testBit u
def strictCheck : Bool :=
  carrier.all fun u => !(rel u u) &&
    carrier.all fun v => (!(rel u v) || decide (u<v)) &&
      carrier.all fun w => (!(rel u v && rel v w) || rel u w)
theorem poset_control : strictCheck = true := by decide +kernel

abbrev Pair := Nat × Nat
def orders : List (List Nat) := generate rel 14 carrier
def pairs : List Pair := carrier.flatMap fun i =>
  (carrier.filter fun j => i<j && !(rel i j || rel j i)).map fun j => (i,j)
def before (w : List Nat) (p : Pair) : Bool := w.idxOf p.1 < w.idxOf p.2
def mass (p : Pair) : Nat := (orders.filter (before · p)).length
def minority (p : Pair) : Pair := if 2*mass p ≤ orders.length then p else (p.2,p.1)
def events : List Pair := pairs.map minority
def outside (a b : Pair) : Nat :=
  (orders.filter fun w => before w a && !(before w b)).length
def balance (p : Pair) : Nat := min (mass p) (mass (p.2,p.1))
def best : Nat := (pairs.map balance).foldl max 0
def topEvents : List Pair := events.filter fun p => mass p == 288
def viable (a b : Pair) : Bool := orders.length ≤ 2*mass b + outside a b

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem count_and_tops :
    orders.length = 806 ∧ best = 288 ∧ topEvents = [(6,5),(9,7)] := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem wrong_for_every_partner :
    events.all (fun a => !(viable a (6,5)) && !(viable a (9,7))) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem lower_but_valid :
    ((1,0):Pair) ∈ events ∧ ((2,1):Pair) ∈ events ∧
    mass (1,0) = 281 ∧ mass (2,1) = 244 ∧ outside (2,1) (1,0) = 244 ∧
    viable (2,1) (1,0) = true := by
  decide +kernel

theorem no_top_certificate (a b : Pair) (ha : a ∈ events) (hb : b ∈ events)
    (ht : mass b = best) : viable a b = false := by
  rw [count_and_tops.2.1] at ht
  have hbt : b ∈ topEvents := by
    exact List.mem_filter.mpr ⟨hb, by simp [ht]⟩
  rw [count_and_tops.2.2] at hbt
  have h := List.all_eq_true.mp wrong_for_every_partner a ha
  have hh : b = (6,5) ∨ b = (9,7) := by simpa using hbt
  have hf : viable a (6,5) = false ∧ viable a (9,7) = false := by simpa using h
  rcases hh with eq | eq
  · simpa [eq] using hf.1
  · simpa [eq] using hf.2

#print axioms generate_exact
#print axioms poset_control
#print axioms count_and_tops
#print axioms no_top_certificate
#print axioms lower_but_valid

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem distinct_orders : orders.Nodup := by decide +kernel

def chainA : List Nat := [0,2,4,6,9,10,13]
def chainB : List Nat := [1,3,5,7,8,11,12]
def chainCheck (xs : List Nat) : Bool :=
  xs.all fun a => xs.all fun b => a == b || rel a b || rel b a

theorem width_two_control :
    chainCheck chainA = true ∧ chainCheck chainB = true ∧
    carrier.all (fun v => chainA.contains v || chainB.contains v) = true ∧
    rel 0 1 = false ∧ rel 1 0 = false := by
  decide +kernel

theorem cross_summand_control : 3*288*806-288*288 < (806:Nat)*(806:Nat) := by
  decide +kernel

#print axioms distinct_orders
#print axioms width_two_control
#print axioms cross_summand_control

end GoldGreedyCounterexample
