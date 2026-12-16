import MathProofs.ATSPCore.Floods
import MathProofs.ATSPCore.LowCode
import MathProofs.ATSPCore.Controller

/-! An explicit instruction list for the greedy deletion witness. The
cleanness test stores each walk layer once and reads it in the next
layer. One test runs for each label of the deletion order and one more
decides the retained set itself. -/
namespace ATSPCore.Emit
open Circuit Finset Form

variable {J V I : Type} {b : ℕ}

/-- The strict test `F + K < w` through one port. -/
def over (b : ℕ) (u v : V) (i : I) : Form (BusIn V I b) :=
  let r : Bus (BusIn V I b) := word (b := b) fun j => Sum.inl (Sum.inr (Sum.inl (u,i),some j))
  let c : Bus (BusIn V I b) := word (b := b) fun j => Sum.inl (Sum.inr (Sum.inr (i,v),some j))
  let w : Bus (BusIn V I b) := word (b := b) fun j => Sum.inl (Sum.inl (u,v,j))
  add (add (add r c) (fun j => neg (w j))) one (b+2)

theorem over_ok (a : Instance V I b) (S : Finset V) (u v : V) (i : I) :
    ((over b u v i).val (load (a,S)) = true ↔ a.N.F u i + a.N.K i v < a.w u v) ∧
    (over b u v i).size ≤ cmpCost b := by
  let x := load (a,S)
  have r := word_ok x (fun j => .inl (.inr (.inl (u,i),some j))) (a.row u i)
    (by intro j; simp [x,load,fields])
  have c := word_ok x (fun j => .inl (.inr (.inr (i,v),some j))) (a.col i v)
    (by intro j; simp [x,load,fields])
  have w := word_ok x (fun j => .inl (.inl (u,v,j))) (a.price u v)
    (by intro j; simp [x,load,fields])
  have t := ((r.add c).add w.inv).add (reads_one x (b+3))
  have lo : fits (a.N.F u i + a.N.K i v + (-1-a.w u v) + 1) (b+2) := by
    have h₁ := a.row u i
    have h₂ := a.col i v
    have := a.price u v
    unfold fits at *
    rw [pow_add]
    norm_num
    omega
  constructor
  · have e := (t.bit (b+2) (by omega)).trans (sign lo le_rfl)
    unfold over
    unfold x at e
    rw [e]
    omega
  apply (t.bound (b+2) (by omega)).trans
  simp only [cmpCost,addCost,zero_add]
  omega

/-- Port `i` offers a cheaper path from `u` to `v`. -/
def offer (b : ℕ) (u v : V) (i : I) : Form (BusIn V I b) :=
  both (port (.inl (.inr (.inl (u,i),none))))
    (both (port (.inl (.inr (.inr (i,v),none)))) (over b u v i))

theorem offer_ok (a : Instance V I b) (S : Finset V) (u v : V) (i : I) :
    ((offer b u v i).val (load (a,S)) = true ↔
      a.N.emit u i ∧ a.N.accept i v ∧ a.N.F u i + a.N.K i v < a.w u v) ∧
    (offer b u v i).size ≤ cmpCost b + 2 := by
  obtain ⟨e,t⟩ := over_ok a S u v i
  constructor
  · simp only [offer,val_both,val_port,e]
    simp [load,fields]
  simp only [offer,size_both,size_port]
  omega

section Tests
variable [Fintype I] [DecidableEq V]

/-- The forbidden pair test, the dual of `mandatory`. -/
def forbidden (p : Order I) (b : ℕ) (u v : V) : Form (BusIn V I b) :=
  both (lit (decide (u ≠ v))) (anyIn (offer b u v) p.items)

theorem forbidden_ok (p : Order I) (a : Instance V I b) (S : Finset V) (u v : V) :
    ((forbidden p b u v).val (load (a,S)) = true ↔ a.N.high a.w u v) ∧
      (forbidden p b u v).size ≤ testCost (Fintype.card I) b := by
  have r (i : I) := offer_ok a S u v i
  constructor
  · simp only [forbidden,val_both,val_lit,decide_eq_true_eq,val_anyIn,fun i => (r i).1,
      Network.high,p.full,true_and]
  have t := size_anyIn (fun i => (r i).2) p.items
  rw [p.count] at t
  simp only [forbidden,size_both,size_lit,testCost]
  nlinarith

end Tests

/-- Expressions over the ports `J` for the retained labels, the
forbidden pairs and the mandatory arcs of one cleanness test. -/
structure Sieve (J V : Type) where
  keep : V → Form J
  pair : V → V → Form J
  arc : V → V → Form J

namespace Sieve
variable (s : Sieve J V)

def retained [Fintype V] (x : J → Bool) : Finset V := univ.filter fun u => (s.keep u).val x = true
def High (x : J → Bool) (u v : V) : Prop := (s.pair u v).val x = true
def Arc (x : J → Bool) (u v : V) : Prop := (s.arc u v).val x = true

variable [Fintype V] (ov : Order V) [DecidableEq V]

def layer : Net J V := assemble s.keep ov.items

/-- A label begins a walk one step longer if a mandatory arc enters the previous layer. -/
def extend (u : V) : Form (J ⊕ V) :=
  both ((s.keep u).map .inl)
    (anyIn (fun v => both (port (.inr v)) ((s.arc u v).map .inl)) ov.items)

def walks (k : ℕ) : Net J V := Net.rounds (s.layer ov) (assemble (s.extend ov) ov.items) k

def apart : Form J :=
  allIn (fun p : V × V => imp (s.keep p.1) (imp (s.keep p.2) (neg (s.pair p.1 p.2))))
    (ov.pairs ov).items

def verdict : Form (J ⊕ V) :=
  both ((s.apart ov).map .inl) (neg (anyIn (fun v => port (.inr v)) ov.items))

/-- One output bit, true exactly for a clean retained set. -/
def test (L : ℕ) : Net J Unit := (s.walks ov (L+1)).chain (assemble (fun _ => s.verdict ov) [()])

theorem walks_run (x : J → Bool) (k : ℕ) (u : V) :
    (s.walks ov k).run x u = true ↔ u ∈ starts (s.Arc x) (s.retained x) k := by
  induction k generalizing u with
  | zero => simp [walks,Net.rounds,layer,run _ _ ov.full,starts,retained]
  | succ k ih =>
    classical
    rw [walks,Net.rounds_run,run _ _ ov.full,starts,mem_filter]
    simp only [walks] at ih
    simp [extend,retained,Arc,ih,ov.full]

omit [DecidableEq V] in
theorem apart_val (x : J → Bool) :
    (s.apart ov).val x = true ↔ ∀ u ∈ s.retained x, ∀ v ∈ s.retained x, ¬ s.High x u v := by
  simp only [apart,val_allIn,val_imp,val_neg,retained,mem_filter,mem_univ,true_and,High]
  constructor
  · intro h u hu v hv
    exact h (u,v) ((ov.pairs ov).full _) hu hv
  intro h p _ hu hv
  exact h p.1 hu p.2 hv

theorem test_run (x : J → Bool) (L : ℕ) :
    (s.test ov L).run x () = true ↔ Clean (s.High x) (s.Arc x) L (s.retained x) := by
  rw [test,Net.chain_run,run _ _ (fun _ => List.mem_singleton_self _)]
  simp only [verdict,val_both,val_map,Sum.elim_comp_inl,apart_val,val_neg,val_anyIn,val_port,
    Sum.elim_inr,walks_run,Clean,eq_empty_iff_forall_notMem]
  simp [ov.full]

/-- Instructions of the cleanness test with bounds for the three kinds of expression. -/
def sieveCost (n ck cp ca L : ℕ) :=
  n*ck + (L+1)*(n*(ck+n*(ca+2)+1)) + (n*n*(2*ck+cp+4)+n+3)

theorem test_length {ck cp ca : ℕ} (hk : ∀ u, (s.keep u).size ≤ ck)
    (hp : ∀ u v, (s.pair u v).size ≤ cp) (ha : ∀ u v, (s.arc u v).size ≤ ca) (L : ℕ) :
    (s.test ov L).ops.length ≤ sieveCost (Fintype.card V) ck cp ca L := by
  have l0 := count (f := s.keep) ov.items hk
  rw [ov.count] at l0
  have ext (u : V) : (s.extend ov u).size ≤ ck + Fintype.card V*(ca+2) + 1 := by
    have a := size_anyIn (f := fun v => both (port (.inr v) : Form (J ⊕ V)) ((s.arc u v).map .inl))
      (k := ca+1) (fun v => by simp [ha u v]) ov.items
    rw [ov.count] at a
    have := hk u
    have e : Fintype.card V*(ca+1+1) = Fintype.card V*(ca+2) := rfl
    simp only [extend,size_both,size_map]
    omega
  have st := count (f := s.extend ov) ov.items ext
  rw [ov.count] at st
  have w := Net.rounds_length (s.layer ov) (assemble (s.extend ov) ov.items) (L+1)
  have ap : (s.apart ov).size ≤ Fintype.card V*Fintype.card V*(2*ck+cp+4)+1 := by
    have a := size_allIn (k := 2*ck+cp+3)
      (f := fun p : V × V => imp (s.keep p.1) (imp (s.keep p.2) (neg (s.pair p.1 p.2))))
      (fun p => by have := hk p.1; have := hk p.2; have := hp p.1 p.2; simp; omega)
      (ov.pairs ov).items
    rw [(ov.pairs ov).count,Fintype.card_prod] at a
    exact a
  have em := size_anyIn (f := fun v => (port (.inr v) : Form (J ⊕ V))) (k := 0)
    (fun v => by simp) ov.items
  rw [ov.count] at em
  have v : (s.verdict ov).size ≤ Fintype.card V*Fintype.card V*(2*ck+cp+4)+Fintype.card V+3 := by
    simp only [verdict,size_both,size_map,size_neg]
    omega
  have fin := count (f := fun _ : Unit => s.verdict ov) [()] (fun _ => v)
  rw [test,Net.chain_length]
  change _ + (Net.rounds (s.layer ov) (assemble (s.extend ov) ov.items) (L+1)).ops.length ≤ _
  rw [w]
  unfold sieveCost
  simp only [List.length_singleton,one_mul] at fin
  have := Nat.mul_le_mul_left (L+1) st
  unfold layer at *
  omega

end Sieve

/-- An instance with all fields zero. Gate counts do not depend on the data. -/
def idle (V I : Type) (b : ℕ) : Instance V I b :=
  ⟨⟨fun _ _ => False,fun _ _ => 0,fun _ _ => False,fun _ _ => False,fun _ _ => 0,fun _ _ => 0⟩,
    fun _ _ => 0,fun _ _ => safe_zero b,fun _ _ => safe_zero b,fun _ _ => safe_zero b⟩

section Engine
variable [Fintype V] [Fintype I] [DecidableEq V] (ov : Order V) (oi : Order I) (b L : ℕ)

/-- The original ports and the labels retained so far. -/
abbrev Wide (V I : Type) (b : ℕ) := BusIn V I b ⊕ V

/-- Forbidden pairs and mandatory arcs are read from the original ports. -/
def probe (keep : V → Form (Wide V I b)) : Sieve (Wide V I b) V :=
  ⟨keep,fun u v => (forbidden oi b u v).map .inl,fun u v => (mandatory oi b u v).map .inl⟩

/-- The current labels without `v`. -/
def without (v : V) (u : V) : Form (Wide V I b) := if u = v then low else port (.inr u)

/-- The labels of the original set. -/
def given (u : V) : Form (Wide V I b) := port (.inl (.inr u))

/-- Try to discard `v`. It returns when the remaining labels are clean. -/
def discard (v : V) : Net (Wide V I b) V :=
  ((probe oi b (without (I := I) (b := b) v)).test ov L).chain
    (assemble (fun y => if y = v then both (port (.inl (.inr v))) (port (.inr ()))
      else port (.inl (.inr y))) ov.items)

def keepAll : Net (BusIn V I b) V := assemble (fun u => port (.inr u)) ov.items

/-- Report the shrunken set unless the original set is clean. -/
def report : Net (Wide V I b) V :=
  ((probe oi b (given (I := I) (b := b))).test ov L).chain
    (assemble (fun y => both (neg (port (.inr ()))) (port (.inl (.inr y)))) ov.items)

def mainNet : Engine V I b :=
  (Net.fold (discard ov oi b L) (keepAll (I := I) (b := b) ov) ov.items).chain (report ov oi b L)

/-- The generated search engine. Without labels it has no instructions. -/
def searchNet : Engine V I b :=
  match ov.items with
  | [] => Net.blank
  | _ :: _ => mainNet ov oi b L

local notation "n" => Fintype.card V
local notation "t" => testCost (Fintype.card I) b

lemma probe_length (keep : V → Form (Wide V I b)) (hk : ∀ u, (keep u).size ≤ 0) :
    ((probe oi b keep).test ov L).ops.length ≤ Sieve.sieveCost n 0 t t L := by
  apply Sieve.test_length _ _ hk
  · intro u v
    simpa [probe] using (forbidden_ok oi (idle V I b) ∅ u v).2
  intro u v
  simpa [probe] using (mandatory_ok oi (idle V I b) ∅ u v).2

lemma discard_length (v : V) :
    (discard ov oi b L v).ops.length ≤ Sieve.sieveCost n 0 t t L + n := by
  have c := probe_length ov oi b L (without (I := I) (b := b) v)
    (fun u => by unfold without; split <;> simp)
  have o := count (k := 1) (f := fun y => if y = v then both (port (.inl (.inr v)))
      (port (.inr ())) else (port (.inl (.inr y)) : Form (Wide V I b ⊕ Unit))) ov.items
    (fun y => by split <;> simp)
  rw [ov.count,mul_one] at o
  rw [discard,Net.chain_length]
  omega

lemma report_length : (report ov oi b L).ops.length ≤ Sieve.sieveCost n 0 t t L + n*2 := by
  have c := probe_length ov oi b L (given (I := I) (b := b)) (fun u => by simp [given])
  have o := count (k := 2) (f := fun y => both (neg (port (.inr ())))
      (port (.inl (.inr y)) : Form (Wide V I b ⊕ Unit))) ov.items (fun y => by simp)
  rw [ov.count] at o
  rw [report,Net.chain_length]
  omega

lemma main_length : (mainNet ov oi b L).ops.length ≤
    n*(Sieve.sieveCost n 0 t t L + n) + (Sieve.sieveCost n 0 t t L + n*2) := by
  have k : (keepAll (I := I) (b := b) ov).ops.length ≤ 0 := by
    have := count (k := 0) (f := fun u => (port (.inr u) : Form (BusIn V I b))) ov.items
      (fun u => by simp)
    simpa [keepAll] using this
  have f := Net.fold_length (discard ov oi b L) (keepAll (I := I) (b := b) ov) ov.items
    (discard_length ov oi b L)
  rw [ov.count] at f
  have r := report_length ov oi b L
  rw [mainNet,Net.chain_length]
  omega

lemma sieve_fits (k u L : ℕ) : Sieve.sieveCost k 0 u u L ≤ cleanCost k u L := by
  have h : (L+1)*(k*(0+k*(u+2)+1)) ≤ (L+1)*walkLayer k u :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  unfold Sieve.sieveCost cleanCost pairCost
  nlinarith [h]

theorem search_count : (searchNet ov oi b L).ops.length ≤ obstructionGates n (Fintype.card I) b L := by
  unfold searchNet
  split
  · simp
  next h =>
    have one : 1 ≤ n := by rw [← ov.count,h]; simp
    have m := main_length ov oi b L
    have c := sieve_fits n t L
    unfold obstructionGates oracleCost pruneCost
    generalize Sieve.sieveCost n 0 t t L = s at m c
    generalize cleanCost n t L = C at c
    have a : n*(s+n) ≤ n*(C+n) := Nat.mul_le_mul_left _ (by omega)
    have d : s ≤ n*C := c.trans (Nat.le_mul_of_pos_left _ one)
    have e : n ≤ n*n := Nat.le_mul_self n
    nlinarith

end Engine

section Semantics
open scoped Classical
variable [Fintype V] [Fintype I] {ov : Order V} {oi : Order I} {b L : ℕ}

omit [Fintype V] in
lemma probe_high (keep : V → Form (Wide V I b)) (a : Instance V I b) (S : Finset V)
    (y : V → Bool) : (probe oi b keep).High (Sum.elim (load (a,S)) y) = a.N.high a.w := by
  funext u v
  exact propext (by
    simp only [Sieve.High,probe,val_map,Sum.elim_comp_inl]
    exact (forbidden_ok oi a S u v).1)

omit [Fintype V] in
lemma probe_arc (keep : V → Form (Wide V I b)) (a : Instance V I b) (S : Finset V)
    (y : V → Bool) : (probe oi b keep).Arc (Sum.elim (load (a,S)) y) = a.N.low a.w := by
  funext u v
  exact propext (by
    simp only [Sieve.Arc,probe,val_map,Sum.elim_comp_inl]
    exact (mandatory_ok oi a S u v).1)

theorem discard_run (a : Instance V I b) (S T : Finset V) (v : V) :
    (discard ov oi b L v).run (Sum.elim (load (a,S)) (vector T)) =
      vector (prune (Clean (a.N.high a.w) (a.N.low a.w) L) v T) := by
  funext y
  have t := (probe oi b (without (I := I) (b := b) v)).test_run ov
    (Sum.elim (load (a,S)) (vector T)) L
  rw [probe_high,probe_arc] at t
  have r : (probe oi b (without (I := I) (b := b) v)).retained
      (Sum.elim (load (a,S)) (vector T)) = T.erase v := by
    ext u
    rw [Sieve.retained,mem_filter]
    by_cases h : u = v <;> simp [probe,without,h,vector]
  rw [r] at t
  rw [discard,Net.chain_run,run _ _ ov.full,Bool.eq_iff_iff]
  unfold prune
  by_cases h1 : y = v
  · subst h1
    by_cases h2 : Clean (a.N.high a.w) (a.N.low a.w) L (T.erase y)
    · simp [t.mpr h2,h2,vector]
    simp [t,h2,vector]
  by_cases h2 : Clean (a.N.high a.w) (a.N.low a.w) L (T.erase v) <;> simp [vector,h1,h2]

theorem report_run (a : Instance V I b) (S B : Finset V) :
    (report ov oi b L).run (Sum.elim (load (a,S)) (vector B)) =
      vector (if Clean (a.N.high a.w) (a.N.low a.w) L S then ∅ else B) := by
  funext y
  have t := (probe oi b (given (I := I) (b := b))).test_run ov
    (Sum.elim (load (a,S)) (vector B)) L
  rw [probe_high,probe_arc] at t
  have r : (probe oi b (given (I := I) (b := b))).retained
      (Sum.elim (load (a,S)) (vector B)) = S := by
    ext u
    rw [Sieve.retained,mem_filter]
    simp [probe,given,load,vector]
  rw [r] at t
  rw [report,Net.chain_run,run _ _ ov.full,Bool.eq_iff_iff]
  by_cases h : Clean (a.N.high a.w) (a.N.low a.w) L S
  · simp [t.mpr h,h,vector]
  simp [t,h,vector]

theorem fold_shrink (a : Instance V I b) (S : Finset V) (l : List V) (T : Finset V) :
    l.foldl (fun y v => (discard ov oi b L v).run (Sum.elim (load (a,S)) y)) (vector T) =
      vector (shrink (Clean (a.N.high a.w) (a.N.low a.w) L) l T) := by
  induction l generalizing T with
  | nil => rfl
  | cons v l ih =>
    rw [List.foldl_cons,discard_run,ih]
    rfl

omit [Fintype I] in
theorem keepAll_run (a : Instance V I b) (S : Finset V) :
    (keepAll (I := I) (b := b) ov).run (load (a,S)) = vector S := by
  funext u
  rw [keepAll,run _ _ ov.full]
  rfl

theorem main_run (a : Instance V I b) (S : Finset V) :
    (mainNet ov oi b L).run (load (a,S)) = vector (emittedIn ov.items a L S) := by
  funext y
  rw [mainNet,Net.chain_run,Net.fold_run,keepAll_run,fold_shrink,report_run]
  rfl

/-- The generated engine returns the greedy witness for the deletion order of `ov`. -/
theorem search_correct (a : Instance V I b) : ImplementsIn ov.items (searchNet ov oi b L) a L := by
  intro S
  unfold searchNet
  split
  next h =>
    funext y
    have := ov.full y
    rw [h] at this
    exact absurd this List.not_mem_nil
  exact main_run a S

theorem search_implements (a : Instance V I b) : Implements (searchNet ov oi b L) a L :=
  ⟨ov.items,ov.full,search_correct a⟩

end Semantics

end ATSPCore.Emit
