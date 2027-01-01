import URMPostorderGraphBitmap

/-!
Max-plus tables with fixed-width keys and signed machine words. The
addition law holds modulo the word size. The comparison law needs
the range proof on both operands, even for a losing proposal.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Bitmap
open Profiles
open Typed (Algebra Rows put collect probe scale single pair)
variable {p w t m n s : Nat}

abbrev Proposal (t : Nat) := Key t × Int

def Good (w m : Nat) (x : Proposal t) := Valid x.1 ∧ x.2.natAbs ≤ m*2^w

def store (s : Nat) (x : Proposal t) : BitVec (size t) × BitVec s :=
  (encode x.1,BitVec.ofInt s x.2)

def packed (t s : Nat) : Algebra (BitVec (size t)) (BitVec s) t where
  best x y := BitVec.ofInt s (max x.toInt y.toInt)
  mul x y := x + y
  start := (alg t).start.map (store s)
  unary u x := (unary u (decode x)).map (store s)
  join x y := (join (decode x) (decode y)).map (store s)

theorem inject {x y : Key t} (a : Valid x) (b : Valid y) :
    encode x = encode y ↔ x = y :=
  ⟨fun eq => (recover a).symm.trans ((congrArg decode eq).trans (recover b)),congrArg encode⟩

theorem insert {x : Proposal t} {xs : List (Proposal t)} (le : n ≤ m)
    (hx : Good w n x) (hs : ∀ y ∈ xs, Good w n y) :
    let s := width m w
    put (packed t s) (store s x) (xs.map (store s)) = (put (alg t) x xs).map (store s) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy := hs y List.mem_cons_self
    have rec' := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    have bound {r : Proposal t} (h : Good w n r) :=
      signed r.2 (Nat.le_trans h.2 (Nat.mul_le_mul_right _ le))
    dsimp only at rec' ⊢
    rw [List.map_cons,put,put,rec']
    simp only [store,inject hx.1 hy.1]
    split
    · rw [List.map_cons]
      change (_,BitVec.ofInt _ (max (BitVec.ofInt (width m w) x.2).toInt
        (BitVec.ofInt (width m w) y.2).toInt)) :: _ = _
      rw [bound hx,bound hy]
      rfl
    · rfl

theorem collected {xs : List (Proposal t)} (le : n ≤ m) (hs : ∀ y ∈ xs, Good w n y) :
    let s := width m w
    collect (packed t s) (xs.map (store s)) = (collect (alg t) xs).map (store s) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have tail : ∀ z ∈ ys, Good w n z := fun z hz => hs z (List.mem_cons_of_mem _ hz)
    dsimp only
    rw [List.map_cons,collect,List.foldr_cons]
    have later := ih tail
    dsimp only [collect] at later
    rw [later]
    exact insert le (hs y List.mem_cons_self)
      (fun z hz => tail z (Winners.subset (alg t) (fun _ _ => rfl) ys hz))

theorem lookup (k : Key t) (ok : Valid k) (xs : List (Proposal t)) (s : Nat)
    (hs : ∀ y ∈ xs, Valid y.1) :
    probe (encode k) (xs.map (store s)) = (probe k xs).map (BitVec.ofInt s) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,probe,probe,ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))]
    simp only [store,inject (hs y List.mem_cons_self) ok]
    split <;> rfl

theorem scaled (v : Int) (xs : List (Proposal t)) (s : Nat) :
    scale (packed t s) (BitVec.ofInt s v) (xs.map (store s)) =
      (scale (alg t) v xs).map (store s) := by
  simp only [scale,List.map_map,Function.comp_def,packed,store,alg,BitVec.ofInt_add]

theorem singleRow (u : Script.Unary t) (x : Proposal t) (s : Nat) (ok : Valid x.1) :
    single (packed t s) u (store s x) = (single (alg t) u x).map (store s) := by
  change scale (packed t s) (BitVec.ofInt s x.2)
    ((unary u (decode (encode x.1))).map (store s)) = _
  rw [recover ok,scaled]
  rfl

theorem pairRow (x y : Proposal t) (s : Nat) (a : Valid x.1) (b : Valid y.1) :
    pair (packed t s) (store s x) (store s y) = (pair (alg t) x y).map (store s) := by
  change scale (packed t s) (BitVec.ofInt s x.2)
    (scale (packed t s) (BitVec.ofInt s y.2)
      ((join (decode (encode x.1)) (decode (encode y.1))).map (store s))) = _
  rw [recover a,recover b,scaled,scaled]
  rfl

end URMBitRun.Graph.Bitmap

#print axioms URMBitRun.Graph.Bitmap.inject
#print axioms URMBitRun.Graph.Bitmap.insert
#print axioms URMBitRun.Graph.Bitmap.collected
#print axioms URMBitRun.Graph.Bitmap.lookup
#print axioms URMBitRun.Graph.Bitmap.scaled
#print axioms URMBitRun.Graph.Bitmap.singleRow
#print axioms URMBitRun.Graph.Bitmap.pairRow
