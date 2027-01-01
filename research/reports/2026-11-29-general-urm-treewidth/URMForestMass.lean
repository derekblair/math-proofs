import URMForestReadout

/-!
Keep the ring coordinate through both binds and every competition.
The only test on an entry's value is comparison of the signed weights.
In particular, cancellation modulo a power of two cannot erase a key.
-/
set_option autoImplicit false
namespace URMForestLift.Reduction.Summary.Bits.Program.Ordered.Mass
open URMChoice URMBitRun.Graph
variable {A : Type} [CommRing A] {R b t : ℕ}

abbrev Payload (R : ℕ) (A : Type) := BitVec R × A

def save (R : ℕ) (x : Value A) : Payload R A := (BitVec.ofInt R x.1,x.2)
def read (x : Payload R A) : Value A := (x.1.toInt,x.2)

def trim (R : ℕ) (xs : Rows (State b) A) :=
  (xs.map (row (save R))).take (ForestTrial.count b)

omit [CommRing A] in
theorem trimmed {xs : Rows (State b) A} (h : xs.length ≤ branches b) :
    trim R xs = xs.map (row (save R)) := by
  apply List.take_of_length_le
  rw [List.length_map,ForestTrial.count,Nat.add_comm]
  exact h

def alg (X : A) (R t : ℕ) : Typed.Algebra (ForestKey.Key (t+1)) (Payload R A) t where
  best x y := save R (best (read x) (read y))
  mul x y := (x.1+y.1,x.2*y.2)
  start := [(label (key (initial (t+1))),save R (0,1))]
  unary op k := trim R (one X op (unpack k))
  join k l := trim R (join (unpack k) (unpack l))

def model (X : A) (R t : ℕ) : Model X (Payload R A) R t where
  a := alg X R t
  save := save R
  collision x y hx hy := by
    have left : read (save R x) = x := Prod.ext hx rfl
    have right : read (save R y) = y := Prod.ext hy rfl
    change save R (best (read (save R x)) (read (save R y))) = _
    rw [left,right]
  product x y := Prod.ext (BitVec.ofInt_add (n := R) x.1 y.1).symm rfl
  leaf := rfl
  localRow op u hu := by
    change trim R (one X op (unpack (label u))) = _
    rw [recover hu]
    apply trimmed
    cases op with
    | add i => exact intro_length i u hu
    | drop i => exact drop_length i u
    | edge i j r a w => exact edge_length X i j r a w u
  combine u v hu hv := by
    change trim R (join (unpack (label u)) (unpack (label v))) = _
    rw [recover hu,recover hv]
    exact trimmed (join_length u v hu hv)

theorem fits (X : A) (R t : ℕ) :
    Ordinal.Fits (alg X R t) (Width.proposal (t+1)) where
  leaf := Nat.pow_pos (by decide)
  unary _ _ := Nat.le_trans (List.length_take_le ..) (ForestTrial.capacity _)
  join _ _ := Nat.le_trans (List.length_take_le ..) (ForestTrial.capacity _)

end URMForestLift.Reduction.Summary.Bits.Program.Ordered.Mass

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Mass.trimmed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Mass.model
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Ordered.Mass.fits
