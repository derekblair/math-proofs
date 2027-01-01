import URMForestPacket
import URMForestScores
import URMContributions

/-!
Concrete ordered proposals for the signed controller. Use the numbered
program's comparison order on visible codes. Exchange the distinguished
canonical key with the zero key. Neither truncation nor the fallback
key is used on a reachable proposal.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Ordered
open URMChoice Scores URMBitRun.Graph
open ForestKey (Key)
attribute [local instance] ForestTrial.eqKey
variable {b t R : ℕ} {A : Type} [CommRing A]

def raw (u : State b) : Key b :=
  if h : u.1 ≤ 3*b ∧ u.2.1 ≤ 3*b then
    Packet.layout b ⟨⟨u.1,Nat.lt_succ_of_le h.1⟩,⟨u.2.1,Nat.lt_succ_of_le h.2⟩,u.2.2⟩
  else ForestKey.empty b

def exchange (b : ℕ) := Equiv.swap (raw (key (initial b))) (ForestKey.empty b)
def label (u : State b) := exchange b (raw u)
def unpack (k : Key b) := forgetBounds ((Packet.layout b).symm ((exchange b).symm k))

theorem root (b : ℕ) : label (key (initial b)) = ForestKey.empty b := by
  simp [label,exchange]

theorem recover {u : State b} (h : Good u) : unpack (label u) = u := by
  have dim : u.1 ≤ 3*b ∧ u.2.1 ≤ 3*b := ⟨h.2.1,h.2.2.1⟩
  rw [unpack,label,Equiv.symm_apply_apply,raw,dite_eq_left dim,Equiv.symm_apply_apply]
  rfl

theorem same {u v : State b} (hu : Good u) (hv : Good v) :
    label u = label v ↔ u = v :=
  ⟨fun e => (recover hu).symm.trans ((congrArg unpack e).trans (recover hv)),congrArg label⟩

def encode (R : ℕ) (x : State b × ℤ) := (label x.1,BitVec.ofInt R x.2)
def store (R : ℕ) (x : State b × Value A) := encode R (Scores.project x)

def limit (R : ℕ) (xs : Rows (State b) ℤ) : ForestTrial.Offers b R :=
  ⟨((xs.map Scores.project).map (encode R)).take (ForestTrial.count b), List.length_take_le ..⟩

omit [CommRing A] in
theorem exact_list {xs : Rows (State b) ℤ} {ys : Rows (State b) A}
    (eq : xs.map Scores.project = ys.map Scores.project) (le : ys.length ≤ branches b) :
    (limit R xs).val = ys.map (store R) := by
  have len : ((ys.map Scores.project).map (encode R)).length ≤ ForestTrial.count b := by
    rw [List.length_map,List.length_map,ForestTrial.count,Nat.add_comm]
    exact le
  simp only [limit,eq,List.take_of_length_le len]
  exact List.map_map

def one (X : A) : Script.Unary t → State (t+1) → Rows (State (t+1)) A
  | .add i => introduce i
  | .drop i => forget i
  | .edge i j r a w => edge X i j r a w

def rules (R t : ℕ) : ForestTrial.Rules t R where
  start := limit R [(key (initial (t+1)),0,1)]
  unary op k := limit R (one 1 op (unpack k))
  join k l := limit R (join (unpack k) (unpack l))

def alg (R t : ℕ) := ForestTrial.alg (rules R t)

theorem start (R t : ℕ) :
    (alg R t).start = ([(key (initial (t+1)),0,(1 : A))]).map (store R) := by
  exact exact_list (xs := [(key (initial (t+1)),0,1)]) rfl
    (le_trans (by decide : 1 ≤ 2) (two_branches _))

theorem unary (X : A) (op : Script.Unary t) {u : State (t+1)} (h : Good u) :
    (alg R t).unary op (label u) = (one X op u).map (store R) := by
  change (limit R (one 1 op (unpack (label u)))).val = _
  rw [recover h]
  apply exact_list
  · cases op with
    | add i => exact intro_project i u
    | drop i => exact forget_project i u
    | edge i j r a w => exact edge_project X i j r a w u
  · cases op with
    | add i => exact intro_length i u h
    | drop i => exact drop_length i u
    | edge i j r a w => exact edge_length X i j r a w u

theorem both {u v : State (t+1)} (h : Good u) (g : Good v) :
    (alg R t).join (label u) (label v) = (join (R := A) u v).map (store R) := by
  change (limit R (join (unpack (label u)) (unpack (label v)))).val = _
  rw [recover h,recover g]
  exact exact_list (join_project u v) (join_length u v h g)

end URMForestLift.Reduction.Summary.Bits.Program.Ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.root
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.recover
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.same
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.exact_list
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.rules
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.unary
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.both

namespace URMForestLift.Reduction.Summary.Bits.Program.Ordered
open URMChoice URMBitRun.Graph
variable {t R b : ℕ} {A B : Type} [CommRing A]

def row (save : Value A → B) (x : State b × Value A) := (label x.1,save x.2)

/-- The score-only and histogram implementations have different
payloads. They use the same order and the same exact comparison domain. -/
structure Model (X : A) (B : Type) (R t : ℕ) where
  a : Typed.Algebra (ForestKey.Key (t+1)) B t
  save : Value A → B
  collision : ∀ x y : Value A, (BitVec.ofInt R x.1).toInt = x.1 →
    (BitVec.ofInt R y.1).toInt = y.1 → a.best (save x) (save y) = save (best x y)
  product : ∀ x y, a.mul (save x) (save y) = save (times x y)
  leaf : a.start = [(label (key (initial (t+1))), save (0,1))]
  localRow : ∀ op u, Good u → a.unary op (label u) = (one X op u).map (row save)
  combine : ∀ u v, Good u → Good v → a.join (label u) (label v) =
    (join (R := A) u v).map (row save)

def scores (X : A) (R t : ℕ) : Model X (BitVec R) R t where
  a := alg R t
  save x := BitVec.ofInt R x.1
  collision x y hx hy := by
    change BitVec.ofInt R (max (BitVec.ofInt R x.1).toInt (BitVec.ofInt R y.1).toInt) = _
    rw [hx,hy]
    rfl
  product x y := (BitVec.ofInt_add (n := R) x.1 y.1).symm
  leaf := start (A := A) R t
  localRow op _ hu := unary X op hu
  combine _ _ hu hv := both (A := A) hu hv

end URMForestLift.Reduction.Summary.Bits.Program.Ordered
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.scores
