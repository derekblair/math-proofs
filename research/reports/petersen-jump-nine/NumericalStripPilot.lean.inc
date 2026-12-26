namespace LocalMatching

def allBits : (k : Nat) → List (Bits k)
  | 0 => [()]
  | k+1 => (allBits k).flatMap fun u => [(false,u),(true,u)]

theorem mem_allBits (k : Nat) (u : Bits k) : u ∈ allBits k := by
  induction k with
  | zero =>
    cases u
    rw [allBits]
    exact List.mem_cons_self
  | succ k ih =>
    change Bool × Bits k at u
    rcases u with ⟨b,v⟩
    rw [allBits]
    refine List.mem_flatMap.mpr ⟨v,ih v,?_⟩
    cases b
    · exact List.mem_cons_self
    · exact List.mem_cons.mpr (Or.inr List.mem_cons_self)

def mateFrom (k : Nat) (a : List Nat) (i : Fin (2*k+2)) : Fin (2*k+2) :=
  ⟨a[i.val]! % (2*k+2), Nat.mod_lt _ (by omega)⟩

def matchingCheck (k : Nat) (a : List Nat) : Bool :=
  let m := mateFrom k a
  (a.length == 2*k+2 && a.all (· < 2*k+2)) &&
  ((List.finRange (2*k+2)).all fun i => (m (m i) == i) && decide (m i ≠ i))

theorem matchingCheck_sound (k : Nat) (a : List Nat)
    (h : matchingCheck k a = true) : IsMatching (mateFrom k a) := by
  simp only [matchingCheck, Bool.and_eq_true] at h
  have hz := h.2
  refine ⟨?_,?_⟩
  · intro i
    have hi := List.all_eq_true.mp hz i (by simp)
    simp only [Bool.and_eq_true] at hi
    exact eq_of_beq hi.1
  · intro i
    have hi := List.all_eq_true.mp hz i (by simp)
    simp only [Bool.and_eq_true] at hi
    exact of_decide_eq_true hi.2

def xorCheck (k : Nat) (p : List Nat) (rs : List (List Nat)) : Bool :=
  (allBits k).all fun u =>
    projected k (fromLabelMate k (mateFrom k p)) u ==
    xorList (fun z => projected k (fromLabelMate k (mateFrom k z)) u) rs

theorem xor_map_gate {A B : Type} (f : A → B) (g : B → Bool) (l : List A) :
    xorList g (l.map f) = xorList (fun a => g (f a)) l := by
  induction l with
  | nil => rfl
  | cons a bs ih => simp only [List.map_cons, xorList, ih]

theorem rawChecks_select (k : Nat) (p : List Nat) (rs : List (List Nat))
    (hp : matchingCheck k p = true) (hr : rs.all (matchingCheck k) = true)
    (hs : xorCheck k p rs = true) (e : Fin (2*k+2) → Fin (2*k+2))
    (eh : IsMatching e) (c : MatchConnected (mateFrom k p) e ⟨0,by omega⟩) :
    ∃ z ∈ rs, MatchConnected (mateFrom k z) e ⟨0,by omega⟩ := by
  have hv : ∀ a ∈ rs.map (mateFrom k), IsMatching a := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact matchingCheck_sound k q (List.all_eq_true.mp hr q hq)
  have hc (u : Bits k) : projected k (fromLabelMate k (mateFrom k p)) u =
      xorList (fun z => projected k (fromLabelMate k z) u) (rs.map (mateFrom k)) := by
    have hh := eq_of_beq (List.all_eq_true.mp hs u (mem_allBits k u))
    rw [xor_map_gate]
    exact hh
  obtain ⟨a,ha,hgood⟩ := cknXorLabelledReplacement k (mateFrom k p) e (rs.map (mateFrom k))
    (matchingCheck_sound k p hp) eh hv hc c
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
  exact ⟨z,hz,hgood⟩

namespace NumericalJumpNine

def active : List Nat := [1, 2, 3, 4, 5, 8, 9, 12, 13, 14, 16, 17]
def oldP : List Nat := [4, 7, 8, 9, 0, 6, 5, 1, 2, 3, 11, 10]
def longP : List (List Nat) := [[2, 6, 0, 5, 8, 3, 1, 9, 4, 7, 11, 10], [1, 0, 5, 6, 8, 2, 3, 9, 4, 7, 11, 10], [3, 6, 5, 0, 7, 2, 1, 4, 9, 8, 11, 10], [9, 7, 8, 4, 3, 6, 5, 1, 2, 0, 11, 10], [3, 2, 1, 0, 5, 4, 9, 8, 7, 6, 11, 10]]
def textOld : String := "733365476"
def textLong : List String := ["733473367333654545453476767674733345347333367365333454536534767654736533367333653334533365336734536", "733473476545654745676567367453653333673473453453654765673367456533333674733333456545333674767334536", "733365476545456734767673347453453365673673347454533365676745336533367454745333676567333334733334536", "734565367456736545673334767333336533333454745333676567453333653674533474536733656734533365336734536", "733365476545336734767333347345453365367673336533333334734545347456767365673333347454533365676734536"]

def edges (L left : Nat) (codes : List Nat) : List (Nat × Nat) :=
  ((List.range 10).filterMap fun i =>
    if left.testBit i then some (2*L+10+i, if i=0 then 0 else 2*(i-1)+1) else none) ++
  ((List.range L).flatMap fun j =>
    let v := codes[j]!
    (if v.testBit 0 then [(2*j, if j+1<L then 2*(j+1) else 2*L)] else []) ++
    (if v.testBit 1 then [(2*j+1, if j+9<L then 2*(j+9)+1 else 2*L+1+(j+9-L))] else []) ++
    (if v.testBit 2 then [(2*j,2*j+1)] else []))

def adjacency (L left : Nat) (codes : List Nat) : Array (List Nat) :=
  ((List.range (2*L+20)).map fun v =>
    (edges L left codes).filterMap fun (u,w) => if u=v then some w else if w=v then some u else none).toArray

def follow (A : Array (List Nat)) (L : Nat) :
    Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | f+1, prev, u, seen =>
    if u≥2*L then some (u-2*L,seen)
    else if seen.testBit u then none
    else match A[u]!.filter (· != prev) with
      | [v] => follow A L f u v (seen ||| (1 <<< u))
      | _ => none

def checkStrip (L : Nat) (raw : String) (p : List Nat) : Bool :=
  let codes := raw.toList.map (fun v => v.toNat-48)
  let A := adjacency L 220 codes
  codes.length == L && codes.all (· < 8) &&
  (List.range (2*L)).all (fun u => A[u]!.length == 2) &&
  (List.range 20).all (fun u => A[2*L+u]!.length == (if active.contains u then 1 else 0)) &&
  let finish := (List.range 12).foldl (fun (used : Option Nat) i => do
    let last ← used
    let j := p[i]!
    if i<j then
      let u := 2*L+active[i]!
      match A[u]! with
      | [v] =>
        let (dst,fresh) ← follow A L (2*L+1) u v 0
        if (dst == active[j]!) && ((last &&& fresh)==0) then some (last ||| fresh) else none
      | _ => none
    else some last) (some 0)
  finish == some ((1 <<< (2*L))-1)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem row_valid :
    matchingCheck 5 oldP = true ∧ longP.all (matchingCheck 5) = true ∧
    xorCheck 5 oldP longP = true := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem literal_strips :
    checkStrip 9 textOld oldP = true ∧
      (textLong.zip longP).all (fun (s,p) => checkStrip 99 s p) = true := by decide +kernel

theorem sample_connected_replacement (e : Fin 12 → Fin 12)
    (eh : IsMatching e) (c : MatchConnected (mateFrom 5 oldP) e ⟨0,by omega⟩) :
    ∃ z ∈ longP, MatchConnected (mateFrom 5 z) e ⟨0,by omega⟩ :=
  rawChecks_select 5 oldP longP row_valid.1 row_valid.2.1 row_valid.2.2 e eh c

#print axioms rawChecks_select
#print axioms literal_strips
#print axioms sample_connected_replacement

end NumericalJumpNine
end LocalMatching
