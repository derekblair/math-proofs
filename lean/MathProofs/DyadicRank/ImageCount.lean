import MathProofs.DyadicRank.Assembly
import MathProofs.DyadicRank.Normalize

/-! The prime exclusion product, the field traversals and the integer
sieve take only the two-root image, the order and the pattern inputs.
The original adjacency lists occur only in the correctness statements. -/
noncomputable section
namespace DyadicRank.Arena
open Route Sparse Hier
variable {n : ℕ} {o : Order (Fin n)} {N : Input n} {v : Image n}

def exclusions (v : Image n) : ℕ → List (Fin n) → ℕ → ℕ
  | 0, _, _ => 1
  | d+1, vs, i =>
    let l := left vs
    let r := right vs
    let child := v.mem.read (i-1)
    let side := v.mem.read i
    (exclusions v d l child.1 * exclusions v d r child.2) *
      ((denominator (inputs v.mem side.1) l.toFinset r.toFinset).natAbs *
       (denominator (inputs v.mem side.2) r.toFinset l.toFinset).natAbs)

theorem det_eq {xs ys : List (Fin n)} {p : ℕ} {h : Heap n} (a : Index h p (panel N xs ys).1) :
    denominator (inputs h p) xs.toFinset ys.toFinset =
      denominator N xs.toFinset ys.toFinset := by
  unfold denominator
  rw [data_eq a]

theorem exclusions_eq (d : ℕ) (vs : List (Fin n)) (i : ℕ)
    (t : Represents v.mem d i (route N d vs).1) :
    exclusions v d vs i = common N d vs := by
  induction d generalizing vs i with
  | zero => rfl
  | succ d ih =>
    simp only [route,Represents] at t
    simp only [exclusions, common, ih _ _ t.2.1, ih _ _ t.2.2.1,
      det_eq t.2.2.2.1,det_eq t.2.2.2.2]

def avoid (v : Image n) (o : Order (Fin n)) :=
  max 1 (exclusions v (depth o) o.vertices v.root)

theorem avoid_pos (v : Image n) (o : Order (Fin n)) : 0 < avoid v o :=
  Nat.lt_of_succ_le (le_max_left _ _)

def residue (v : Image n) (o : Order (Fin n)) (diag : Bool) (p : ℕ) [Fact p.Prime]
    (R : ℕ) (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :=
  let a := assemble (ZMod p) v (depth o) o.vertices v.root
  count R diag (ks.map (liftPath (ZMod p))) (fun i => (u i : ZMod p))
    (fun i => (z i : ZMod p)) (depth o) o.vertices (stored o a)

def evaluate (v : Image n) (o : Order (Fin n)) (diag : Bool) (R W : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :=
  reconstruct _ (avoid_pos v o) ((Fintype.card (Fin n) * W)^roles ks) fun p =>
    if h : p.Prime then
      letI : Fact p.Prime := ⟨h⟩
      residue v o diag p R ks u z
    else 0

theorem evaluate_eq (e : Ready o N v) (diag : Bool) (R W : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ) :
    evaluate v o diag R W ks u z = exactOn diag o N R W ks u z := by
  have he : avoid v o = common N (depth o) o.vertices := by
    rw [avoid,exclusions_eq _ _ _ e.tree,max_eq_right (common_pos _ _ _)]
  simp only [evaluate,exactOn,residue,fieldOn,assemble_eq _ e _ _ _ e.tree,he]

theorem signed (o : Order (Fin n)) (N : Input n) (R W : ℕ)
    (ks : List (Weights (Fin n))) (u z : Fin n → ℤ)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hz : ∀ i, |z i| ≤ (W:ℤ))
    (hk : ∀ ws ∈ ks, ∀ w ∈ ws, ∀ i, |w i| ≤ (W:ℤ)) :
    evaluate (Arena.build o N) o true R W ks u z = total N ks u z := by
  rw [evaluate_eq (ready o N),exactOn_eq _ _ _ _ _ _ _ _ hu hz hk,masked_true]

def injections (v : Image n) (o : Order (Fin n)) (R M : ℕ) (u z : Fin n → ℤ)
    {p : ℕ} (w : Fin p → Fin n → ℤ) :=
  Sieve.visit (· - ·) p w (fun zs =>
    evaluate v o false R (Sieve.envelope M p) (Sieve.paths zs) u z)

theorem injections_eq (e : Ready o N v) (R M : ℕ) (u z : Fin n → ℤ)
    {p : ℕ} (w : Fin p → Fin n → ℤ) :
    injections v o R M u z w = Sieve.labeled o N R M u z w := by
  simp only [injections, Sieve.labeled, evaluate_eq e]

def copies (v : Image n) (o : Order (Fin n)) (R p : ℕ) :=
  Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (Sieve.inputBits n p)
    (injections v o R 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)).natAbs

theorem copies_spec (o : Order (Fin n)) (N : Input n) (hn : ∀ i, i ∉ N i)
    (hs : ∀ i j, i ∈ N j ↔ j ∈ N i) (R p : ℕ) (hp : 3 ≤ p) :
    copies (Arena.build o N) o R p = ((Sieve.edgeSets (fun i => (N i).toFinset) p).card,0,
      Sieve.inputBits n p * (Nat.clog 2 (2*p.factorial)+1)) := by
  rw [copies,injections_eq (ready o N)]
  simpa only [Sieve.finish,Sieve.numerator,Fintype.card_fin] using
    Sieve.finish_spec o N hn hs R p hp

end DyadicRank.Arena
