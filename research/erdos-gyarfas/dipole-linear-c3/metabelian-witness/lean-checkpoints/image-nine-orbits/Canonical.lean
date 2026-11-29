import Init
import Coverage
import Linear

namespace ImageNine
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def quickInv (k : Kind) (m : Nat) : Bool :=
  m < bound k &&
    match k with
    | .cyc => m % 3 != 0
    | .elm => (m / 27 * (m % 3)) % 3 != (m / 9 % 3 * (m / 3 % 3)) % 3

theorem cycInvAgree : (List.range 9).all (fun m => quickInv .cyc m == invertible .cyc m) = true := by decide
theorem elmInvAgree : (List.range 81).all (fun m => quickInv .elm m == invertible .elm m) = true := by decide

theorem quickInvAgree (k m) (hm : m < bound k) : quickInv k m = invertible k m := by
  have h : (List.range (bound k)).all (fun m => quickInv k m == invertible k m) = true := by
    cases k
    · exact cycInvAgree
    · exact elmInvAgree
  exact beq_iff_eq.mp (List.all_eq_true.mp h m (List.mem_range.mpr hm))

def generators : Kind → List Nat | .cyc => [1] | .elm => [1,3]

def shortConj (k : Kind) (c m n : Nat) : Bool :=
  (generators k).all fun u => atPoint k c (atPoint k m u) == atPoint k n (atPoint k c u)

theorem shortNecessary (h : Conjugates k c m n) : shortConj k c m n = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply beq_iff_eq.mpr
  apply h
  cases k <;> simp [generators] at ha <;> omega

def smallConjPossible (k : Kind) (m n : Nat) :=
  (List.range (bound k)).any fun c => quickInv k c && shortConj k c m n

def canonicalActionFast (k : Kind) (m : Nat) : Bool :=
  quickInv k m && m != neg k &&
    !(List.range m).any (fun n => smallConjPossible k m n)

def centralizerSuperset (k : Kind) (m : Nat) : List Nat :=
  (List.range (bound k)).filter fun c => quickInv k c && shortConj k c m m

def canonicalRow (k : Kind) (r : Nat × List (Nat × Nat)) : Bool :=
  canonicalActionFast k r.1 &&
    let C := centralizerSuperset k r.1
    r.2.all fun ab =>
      ab.1 < 9 && ab.2 < 9 && ab.1 != ab.2 &&
      !C.any (fun c => pairLess (atPoint k c ab.1) (atPoint k c ab.2) ab.1 ab.2)

theorem cycCanon : (rows .cyc).all (canonicalRow .cyc) = true := by decide
theorem elmCanon : (rows .elm).all (canonicalRow .elm) = true := by decide

theorem canonicalRowAll (k) (r : Nat × List (Nat × Nat)) (hr : r ∈ rows k) :
    canonicalRow k r = true := by
  cases k
  · exact List.all_eq_true.mp cycCanon r hr
  · exact List.all_eq_true.mp elmCanon r hr

theorem canonicalOrbitAction (k) (r : Nat × List (Nat × Nat)) (hr : r ∈ rows k)
    (n c : Nat) (h : Inv k c) (hconj : Conjugates k c r.1 n) :
    r.1 ≤ n := by
  let H := canonicalRowAll k r hr
  have H := (Bool.and_eq_true _ _).mp H |>.1
  have H := (Bool.and_eq_true _ _).mp H |>.2
  apply Nat.le_of_not_gt
  intro hn
  have hc : (quickInv k c && shortConj k c r.1 n) = true := by
    rw [quickInvAgree k c h.1, invertibleComplete h, shortNecessary hconj]
    rfl
  have hnC : smallConjPossible k r.1 n = true :=
    List.any_eq_true.mpr ⟨c,List.mem_range.mpr h.1,hc⟩
  have hnB : (List.range r.1).any (fun n => smallConjPossible k r.1 n) = true :=
    List.any_eq_true.mpr ⟨n,List.mem_range.mpr hn,hnC⟩
  rw [hnB] at H
  contradiction

theorem canonicalOrbitPair (k) (r : Nat × List (Nat × Nat)) (hr : r ∈ rows k)
    (a b c : Nat) (hab : (a,b) ∈ r.2) (h : Inv k c)
    (hconj : Conjugates k c r.1 r.1) :
    pairLess (atPoint k c a) (atPoint k c b) a b = false := by
  have H := (Bool.and_eq_true _ _).mp (canonicalRowAll k r hr) |>.2
  have H := List.all_eq_true.mp H (a,b) hab
  have H := (Bool.and_eq_true _ _).mp H |>.2
  have hC : c ∈ centralizerSuperset k r.1 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr h.1,?_⟩
    rw [quickInvAgree k c h.1, invertibleComplete h, shortNecessary hconj]
    rfl
  cases hb : pairLess (atPoint k c a) (atPoint k c b) a b with
  | false => rfl
  | true =>
    have hb' : (centralizerSuperset k r.1).any
        (fun c => pairLess (atPoint k c a) (atPoint k c b) a b) = true :=
      List.any_eq_true.mpr ⟨c,hC,hb⟩
    rw [hb'] at H
    contradiction

#print axioms canonicalOrbitAction
#print axioms canonicalOrbitPair

end ImageNine
