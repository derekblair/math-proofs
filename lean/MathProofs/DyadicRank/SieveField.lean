import MathProofs.DyadicRank.ImageCount
import MathProofs.DyadicRank.WordVisit
import MathProofs.DyadicRank.SieveRadius

/-! Each prime gets a single copy of each reduced input role. The
pointwise multiplications and alternating sums are implemented on words.
Only the stored leaf contraction still uses abstract field operations. -/
noncomputable section
namespace DyadicRank.WordSieve
open Sieve Bits Finset
variable {V : Type} [Fintype V] {q : ℕ} [Fact q.Prime]

def input (b q k : ℕ) (z : Weight V) :=
  let t := fun x => reduce b q k (z x)
  ((fun x => (t x).1),∑ x, (t x).2)

def inputPrice (b k n : ℕ) := n*(4*(b+1)*k)

theorem input_spec (b : ℕ) (hq : q ≤ 2^b) (M : ℕ) (z : Weight V) (hz : small M z) :
    input b q (Nat.clog 2 (M+1)) z =
      (reprRow q z,inputPrice b (Nat.clog 2 (M+1)) (Fintype.card V)) := by
  have ht (x : V) : (z x).natAbs < 2^Nat.clog 2 (M+1) := by
    have he := hz x
    rw [Int.abs_eq_natAbs] at he
    exact (Nat.lt_succ_of_le (Int.ofNat_le.mp he)).trans_le (Nat.le_pow_clog (by decide) _)
  simp only [input,fun x => reduce_spec b hq _ _ (ht x),sum_const,card_univ,smul_eq_mul,
    inputPrice]
  rfl

variable {n : ℕ} {a : Arena.Image n} {N : Route.Input n} {o : Order (Fin n)}

def unpack (q : ℕ) (x : Row V) (i : V) := (x i : ZMod q)

def onStore (o : Order (Fin n)) (q R : ℕ) (t : Hier.Store (Fin n) (ZMod q) (depth o))
    (u v : Row (Fin n)) (zs : List (Row (Fin n))) : ℕ :=
  (Hier.count R false (zs.map fun z => [unpack q z]) (unpack q u) (unpack q v)
    (depth o) o.vertices (Hier.stored o t)).val

def leaf (a : Arena.Image n) (o : Order (Fin n)) (q : ℕ) [Fact q.Prime] (R : ℕ) :=
  onStore o q R (Arena.assemble (ZMod q) a (depth o) o.vertices a.root)

theorem leaf_spec (e : Arena.Ready o N a) (hg : q.Coprime (Arena.avoid a o)) (R : ℕ)
    (u v : Weight (Fin n)) (zs : List (Weight (Fin n))) :
    leaf a o q R (reprRow q u) (reprRow q v) (zs.map (reprRow q)) =
      (Hier.masked false N (paths zs) u v : ZMod q).val := by
  rw [Arena.avoid,Arena.exclusions_eq _ _ _ e.tree,max_eq_right (Sparse.common_pos _ _ _)] at hg
  have he := Hier.fieldOn_eq false q o N R (paths zs) u v hg
  have ht (z : Weight (Fin n)) : unpack q (reprRow q z) = fun x => (z x : ZMod q) := by
    funext i
    simp [unpack,reprRow]
  rw [← he]
  simp only [leaf,onStore,Arena.assemble_eq _ e _ _ _ e.tree, Hier.fieldOn, List.map_map,
    Function.comp_def, paths, Hier.liftPath, List.map_cons, List.map_nil, ht]

def onLeaf (b q M : ℕ)
    (f : Row (Fin n) → Row (Fin n) → List (Row (Fin n)) → ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) : ℕ × ℕ :=
  let k := Nat.clog 2 (M+1)
  let x := input b q k u
  let y := input b q k v
  let z := fun i => input b q k (w i)
  let r := run b q p (fun i => (z i).1) (f x.1 y.1)
  (r.1,x.2+y.2+(∑ i, (z i).2)+r.2)

def evaluate (a : Arena.Image n) (o : Order (Fin n)) (b q : ℕ) [Fact q.Prime] (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) : ℕ × ℕ :=
  onLeaf b q M (leaf a o q R) u v w

def columns (b n M p : ℕ) :=
  (2+p)*inputPrice b (Nat.clog 2 (M+1)) n + price b n p

theorem evaluate_spec (e : Arena.Ready o N a) (b : ℕ) (hq : q ≤ 2^b)
    (hg : q.Coprime (Arena.avoid a o)) (R M : ℕ)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    evaluate a o b q R M u v w = ((target N u v w : ZMod q).val,columns b n M p) := by
  have hr := run_spec b hq p w (fun zs => Hier.masked false N (paths zs) u v)
    (leaf a o q R (reprRow q u) (reprRow q v)) (leaf_spec e hg R u v)
  simp only [evaluate,onLeaf,input_spec b hq M _ hu,input_spec b hq M _ hv,
    fun i => input_spec b hq M _ (hw i),hr,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,columns,target]
  congr 1
  ring

end DyadicRank.WordSieve
