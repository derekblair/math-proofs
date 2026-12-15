import Std

namespace DirectedCovers

def iterate {V : Type} (f : V → V) : Nat → V → V
  | 0, x => x
  | k+1, x => f (iterate f k x)

theorem iterate_add {V : Type} (f : V → V) (m n : Nat) (x : V) :
    iterate f (m+n) x = iterate f n (iterate f m x) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate,ih]

def mixed {V : Type} (r sigma : V → V) (s : V → Bool) (x : V) : V :=
  if s x then r (sigma x) else r x

theorem forward_closed {V : Type} (r sigma : V → V) (s : V → Bool)
    (h : Function.Injective (mixed r sigma s)) (x : V) (hs : s x = true) :
    s (sigma x) = true := by
  cases ht : s (sigma x) with
  | true => rfl
  | false =>
    have he : mixed r sigma s x = mixed r sigma s (sigma x) := by simp [mixed,hs,ht]
    have hx := h he
    rw [←hx] at ht
    simp [hs] at ht

theorem closed_iterate {V : Type} (sigma : V → V) (s : V → Bool)
    (h : ∀ x, s x = true → s (sigma x) = true) (x : V) (k : Nat)
    (hs : s x = true) : s (iterate sigma k x) = true := by
  induction k with
  | zero => exact hs
  | succ k ih => exact h _ ih

theorem invariant_injective {V : Type} (r sigma : V → V) (s : V → Bool)
    (hr : Function.Injective r) (hsigma : Function.Injective sigma)
    (fixed : ∀ x, s (sigma x) = s x) :
    Function.Injective (mixed r sigma s) := by
  intro x y he
  cases hx : s x <;> cases hy : s y
  · exact hr (by simpa [mixed,hx,hy] using he)
  · have hxy : x = sigma y := hr (by simpa [mixed,hx,hy] using he)
    rw [hxy,fixed y] at hx
    simp [hy] at hx
  · have hxy : sigma x = y := hr (by simpa [mixed,hx,hy] using he)
    have eq := fixed x
    rw [hxy,hy,hx] at eq
    contradiction
  · exact hsigma (hr (by simpa [mixed,hx,hy] using he))

theorem transitive_mixes_two {V : Type} (r sigma : V → V) (s : V → Bool)
    (root : V) (trans : ∀ x y, ∃ k, iterate sigma k x = y)
    (h : Function.Injective (mixed r sigma s)) :
    (∀ x, mixed r sigma s x = r x) ∨
    (∀ x, mixed r sigma s x = r (sigma x)) := by
  cases hs : s root with
  | true =>
    right
    intro x
    rcases trans root x with ⟨k,hk⟩
    have H := closed_iterate sigma s (forward_closed r sigma s h) root k hs
    rw [hk] at H
    simp [mixed,H]
  | false =>
    left
    intro x
    cases hx : s x with
    | false => simp [mixed,hx]
    | true =>
      rcases trans x root with ⟨k,hk⟩
      have H := closed_iterate sigma s (forward_closed r sigma s h) x k hx
      rw [hk,hs] at H
      contradiction

-- Signed binary weights distinguish every nonzero {-1,0,1} edge vector.
def signedCode : List Int → Int
  | [] => 0
  | a::xs => a + 2*signedCode xs

def bound : Nat → Int
  | 0 => 0
  | k+1 => 2*bound k + 1

theorem signed_bound (xs : List Int)
    (valid : ∀ a ∈ xs, -1 ≤ a ∧ a ≤ 1) :
    -bound xs.length ≤ signedCode xs ∧ signedCode xs ≤ bound xs.length := by
  induction xs with
  | nil => simp [signedCode,bound]
  | cons a xs ih =>
    have ha := valid a (by simp)
    have hv := ih (fun b hb => valid b (by simp [hb]))
    simp only [signedCode,List.length_cons,bound]
    omega

theorem signed_zero (xs : List Int)
    (valid : ∀ a ∈ xs, -1 ≤ a ∧ a ≤ 1) (h : signedCode xs = 0) :
    ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := valid a (by simp)
    simp only [signedCode] at h
    have az : a = 0 := by omega
    have hz : signedCode xs = 0 := by omega
    intro b hb
    rcases List.mem_cons.mp hb with (hb | hb)
    · exact hb.trans az
    · exact ih (fun c hc => valid c (by simp [hc])) hz b hb

theorem signed_mod_nonzero (xs : List Int) (p : Int)
    (valid : ∀ a ∈ xs, -1 ≤ a ∧ a ≤ 1)
    (nz : ∃ a ∈ xs, a ≠ 0)
    (hp : 0 < p) (large : bound xs.length < p) :
    signedCode xs % p ≠ 0 := by
  intro hz
  rcases Int.dvd_of_emod_eq_zero hz with ⟨q,hq⟩
  have hb := signed_bound xs valid
  by_cases h0 : q = 0
  · have hc : signedCode xs = 0 := by simpa [h0] using hq
    rcases nz with ⟨a,ha,ann⟩
    exact ann (signed_zero xs valid hc a ha)
  · by_cases hpos : 0 < q
    · have h1 : (1:Int) ≤ q := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ p)
      rw [Int.mul_one,←hq] at h2
      omega
    · have h1 : q ≤ -1 := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ p)
      rw [←hq] at h2
      simp at h2
      omega

-- Voltage accumulation on the integer universal sheet; residues taken after.
def voltageLift {V : Type} (f : V → V) (d : V → Int) (x : V × Int) : V × Int :=
  (f x.1, x.2 + d x.1)

def voltageSum {V : Type} (f : V → V) (d : V → Int) : Nat → V → Int
  | 0, _ => 0
  | k+1, x => voltageSum f d k x + d (iterate f k x)

theorem lift_iterate {V : Type} (f : V → V) (d : V → Int)
    (k : Nat) (x : V) (sheet : Int) :
    iterate (voltageLift f d) k (x,sheet) =
      (iterate f k x, sheet+voltageSum f d k x) := by
  induction k with
  | zero => simp [iterate,voltageSum]
  | succ k ih => simp [iterate,ih,voltageLift,voltageSum,Int.add_assoc]

theorem lift_closed_walk {V : Type} (f : V → V) (d : V → Int)
    (m : Nat) (x : V) (closed : iterate f m x = x) (sheet : Int) (k : Nat) :
    iterate (voltageLift f d) (m*k) (x,sheet) =
      (x,sheet + (k:Int)*voltageSum f d m x) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [Nat.mul_succ,iterate_add,ih,lift_iterate,closed]
    congr 1
    simp [Int.add_mul,Int.add_assoc]

-- A nonzero residue voltage with coprime period gives distinct sheets.
theorem modular_multiple_injective (p d i j : Nat) (_hp : 0 < p)
    (cop : p.Coprime d) (hi : i < p) (hj : j < p)
    (he : (i*d)%p = (j*d)%p) : i = j := by
  have helper : ∀ a b : Nat, a < b → b < p →
      (a*d)%p = (b*d)%p → False := by
    intro a b hab hb hh
    have hA := Nat.mod_add_div (a*d) p
    have hB := Nat.mod_add_div (b*d) p
    rw [hh] at hA
    have mulsub : (b-a)*d = b*d-a*d := Nat.sub_mul _ _ _
    have hq : (a*d)/p ≤ (b*d)/p := Nat.div_le_div_right (Nat.mul_le_mul_right d (Nat.le_of_lt hab))
    have hEq : (b-a)*d = p*((b*d)/p - (a*d)/p) := by
      rw [mulsub,Nat.mul_sub_left_distrib]
      omega
    have hD : p ∣ (b-a)*d := ⟨(b*d)/p-(a*d)/p,hEq⟩
    have hD' := cop.dvd_of_dvd_mul_right hD
    have hd : 0 < b-a := by omega
    have hle := Nat.le_of_dvd hd hD'
    omega
  by_cases h : i < j
  · exact False.elim (helper i j h hj he)
  · by_cases h2 : j < i
    · exact False.elim (helper j i h2 hi he.symm)
    · omega

-- Eight-vertex patch: red path 0..7, blue path 3,0,5, blue 5-cycle 1,6,4,2,7.
def patchEdges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),
   (3,0),(0,5),(1,6),(6,4),(4,2),(2,7),(7,1)]
def ports : List Nat := [0,7,3,5]
def patchAdj (a b : Nat) : Bool :=
  patchEdges.any (fun e => (a==e.1 && b==e.2)||(a==e.2 && b==e.1))

def witness : List (List (List Nat)) :=
  [[[0],[0,1,7],[0,3],[0,5]],[[1,0],[1,7],[1,2,3],[1,6,5]],[[2,1,0],[2,7],[2,3],[2,4,5]],[[3,0],[3,2,7],[3],[3,4,5]],[[4,6,1,0],[4,2,7],[4,3],[4,5]],[[5,0],[5,6,7],[5,4,3],[5]],[[6,1,0],[6,7],[6,4,3],[6,5]],[[7,1,0],[7],[7,2,3],[7,6,5]]]

def pathOK (v t : Nat) (p : List Nat) : Bool :=
  p.head? == some v && p.getLast? == some t &&
  decide p.Nodup && (p.zip p.tail).all (fun e => patchAdj e.1 e.2)

def fanOK (v : Nat) (paths : List (List Nat)) : Bool :=
  paths.length == 4 &&
  (paths.zip ports).all (fun x => pathOK v x.2 x.1) &&
  decide (paths.flatMap List.tail).Nodup

theorem patch_four_port_fans :
    ((List.range 8).zip witness).all (fun p => fanOK p.1 p.2) = true := by decide

-- Sinks 8 (red predecessor) and 9 (predecessor of external blue successor).
def rbPred (w : Nat) : Nat := if w=0 then 8 else w-1
def localStep (p c : List Nat) (v : Nat) : Nat :=
  if v = p.getLast! then 9 else
  match ((p.zip p.tail) ++ (c.zip (c.tail++[c.head!]))).find? (fun e => e.1 == v) with
  | some e => rbPred e.2
  | none => 10

def traceOK (p c first second : List Nat) : Bool :=
  first.head? == some (rbPred p.head!) && second.head? == some 7 &&
  (List.range 8).all (fun v => (first++second).contains v) &&
  (first++second).length == 8 && decide (first++second).Nodup &&
  (first.zip (first.tail++[8])).all (fun e => localStep p c e.1 == e.2) &&
  (second.zip (second.tail++[9])).all (fun e => localStep p c e.1 == e.2)

theorem patch_all_orientations :
    traceOK [3,0,5] [1,6,4,2,7] [2,6,3] [7,0,4,1,5] = true ∧
    traceOK [5,0,3] [1,6,4,2,7] [4,1,5] [7,0,2,6,3] = true ∧
    traceOK [3,0,5] [7,2,4,6,1] [2,3] [7,1,6,0,4,5] = true ∧
    traceOK [5,0,3] [7,2,4,6,1] [4,5] [7,1,6,0,2,3] = true := by decide

-- C10 red and the two parity-class 5-cycles blue.
def baseSigma (evenForward oddForward : Bool) (v : Nat) : Nat :=
  let forward := if v%2=0 then evenForward else oddForward
  (v + (if forward then 2 else 8) + 9)%10

def baseOrbit (a b : Bool) : List Nat := (List.range 10).map (fun k => iterate (baseSigma a b) k 0)
theorem base_all_orientations :
    (baseOrbit true true).Nodup ∧ (baseOrbit true false).Nodup ∧
    (baseOrbit false true).Nodup ∧ (baseOrbit false false).Nodup := by decide

theorem base_laps_return :
    iterate (baseSigma true true) 10 0 = 0 ∧
    iterate (baseSigma true false) 10 0 = 0 ∧
    iterate (baseSigma false true) 10 0 = 0 ∧
    iterate (baseSigma false false) 10 0 = 0 := by decide

theorem residual_edge_count (n s : Nat) (hn : 10 ≤ n) (hs : s ≤ 3) :
    n-s ≤ 2*n-4*s := by omega

end DirectedCovers
#print axioms DirectedCovers.forward_closed
#print axioms DirectedCovers.invariant_injective
#print axioms DirectedCovers.transitive_mixes_two
#print axioms DirectedCovers.signed_mod_nonzero
#print axioms DirectedCovers.lift_closed_walk
#print axioms DirectedCovers.modular_multiple_injective
#print axioms DirectedCovers.patch_four_port_fans
#print axioms DirectedCovers.patch_all_orientations
#print axioms DirectedCovers.base_all_orientations
#print axioms DirectedCovers.base_laps_return
#print axioms DirectedCovers.residual_edge_count
