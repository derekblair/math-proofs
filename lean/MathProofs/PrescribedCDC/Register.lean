import MathProofs.PrescribedCDC.Reduction
import MathProofs.PrescribedCDC.Encode

/-!
# A specific finite obligation

The first line documents the seed. We use the mathematical leaf itself,
so it is in the register by construction. Each further line stores four
little-endian words and the cut bounds in increasing mask order. Any
decoding error would change the required proposition, never its soundness.
-/

namespace MarkedTreeCut.FivePalette.Register

def nibble (u : Nibble) : ℕ := ∑ i : Fin 4, (u i).val * 2 ^ i.val

def index (p : Point) : ℕ := 16 * nibble (pvec p) + nibble (vvec p)

def mask (s : Mask) : ℕ := ∑ i : Marks, if s i then 2 ^ i.val else 0

def unpack (n : ℕ) : Row :=
  ⟨Finset.univ.filter (fun p => n.testBit (index p)),
    fun s => (n >>> (256 + 3 * mask s)) % 8⟩

def block : ℕ → ℕ → List Row
  | 0, _ => []
  | k+1, n => if n = 1 then [] else unpack n :: block k (n >>> 352)

set_option maxHeartbeats 2000000 in
def data : List ℕ := encode_register% (include_str "rows.txt")

def rest : List Row := data.flatMap (block 256)
def rows : List Row := Row.leaf 4 :: rest

/- Each relative order of the two leaves is certified by the first two
rows. The second row is needed when the labels differ. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem first_pair : ∀ i : Marks, PairTest (rows.take 2) (Row.leaf 4) (Row.leaf i) := by
  decide +kernel

theorem enlarge {D E : List Row} (h : D ⊆ E) {a b : Row} (p : PairTest D a b) :
    PairTest E a b := by
  refine ⟨fun x y => ?_,p.2⟩
  rcases p.1 x y with full | ⟨c,hc,k⟩
  · exact .inl full
  · exact .inr ⟨c,h hc,k⟩

def Orders (D : List Row) (a b : Row) : Prop :=
  a.points.card + b.points.card ≤ 256 →
  ¬Separated a.points.card b.points.card → ∀ e : Rename, PairTest D a (b.act e)

theorem Orders.pair {D : List Row} {a b : Row} (h : Orders D a b)
    (small : a.points.card + b.points.card ≤ 256) (e : Rename) : PairTest D a (b.act e) := by
  by_cases s : Separated a.points.card b.points.card
  · exact separated_pair D (by rwa [Row.act_card])
  · exact h small s e

/-- Only ordered pairs involving at least one non-seed row remain. -/
def Pending (xs : List Row) : Prop :=
  let D := Row.leaf 4 :: xs
  (∀ b ∈ xs, Orders D (Row.leaf 4) b) ∧ (∀ a ∈ xs, ∀ b ∈ D, Orders D a b)

instance (D : List Row) (a b : Row) : Decidable (Orders D a b) := by
  unfold Orders
  infer_instance

instance (xs : List Row) : Decidable (Pending xs) := by
  unfold Pending
  dsimp only
  infer_instance

def test (xs : List Row) : Bool := decide (Pending xs)
def accepted : Bool := test rest

theorem test_sound (xs : List Row) (h : test xs = true)
    (seeds : ∀ i, PairTest ((Row.leaf 4 :: xs).take 2) (Row.leaf 4) (Row.leaf i)) :
    Relative (Row.leaf 4 :: xs) := by
  have p : Pending xs := of_decide_eq_true h
  apply SparseTests.sufficient _ (List.mem_cons_self ..)
  intro a ha b hb
  rcases List.mem_cons.mp ha with rfl | ha
  · rcases List.mem_cons.mp hb with rfl | hb
    · intro _ e
      rw [Row.act_leaf]
      exact enlarge (List.take_subset 2 _) (seeds _)
    · exact (p.1 b hb).pair
  · exact (p.2 a ha b hb).pair

theorem relative_of_accepted (h : accepted = true) : Relative rows :=
  test_sound rest h first_pair

theorem solver (h : accepted = true) (x y : Branch Marks) (r : Robust x y) :
    ZeroJoin x y Color :=
  (relative_of_accepted h).valid.solver x y r

end MarkedTreeCut.FivePalette.Register
