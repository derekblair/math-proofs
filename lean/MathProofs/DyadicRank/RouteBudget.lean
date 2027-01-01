import MathProofs.DyadicRank.Access
import MathProofs.DyadicRank.Budget

/-! Routing and dictionary access summed over the actual factor plans.
This counts logical node visits and bit-adder columns. An addressable
memory implementation still has to realize the logical accesses. -/
noncomputable section
namespace DyadicRank.Route
open Sparse Hier
variable {n : ℕ}

def probesAt (N : Input n) : (d : ℕ) → List (Fin n) → Tables n d → ℕ
  | 0, _, _ => 0
  | d+1, vs, t =>
    let l := left vs
    let r := right vs
    probesAt N d l t.ll + probesAt N d r t.rr +
      queries N l r t.lr + queries N r l t.rl

theorem probes_le (N : Input n) (r d : ℕ) (vs : List (Fin n))
    (h : bounded (host N) r d vs) :
    (probesAt N d vs (route N d vs).1 : ℝ) ≤ rate n *
      (prices N 2 d vs + (vs.length:ℝ)*r*d) := by
  induction d generalizing vs with
  | zero => simp [probesAt, prices]
  | succ d ih =>
    obtain ⟨hx,hy,hl,hr⟩ := split_bounds h
    simp only [route, probesAt, Nat.cast_add, prices]
    refine (add_le_add (add_le_add (add_le_add (ih _ hl) (ih _ hr))
      (queries_le N _ _ r hx)) (queries_le N _ _ r hy)).trans_eq ?_
    rw [show vs.length = (left vs).length + (right vs).length by
      rw [← List.length_append, join]]
    push_cast
    ring

def accessBound (N : Input n) (r : ℕ) : ℝ :=
  rate n * (probeRate n r * ((∑ i, (N i).length : ℕ) : ℝ) +
    rowRate (Fin n) n r 2 * n * height n + (n:ℝ)*r*height n)

theorem order_access (N : Input n) (o : Order (Fin n)) (r : ℕ)
    (hr : 1 ≤ r) (h : bounded (host N) r (depth o) o.vertices) :
    (probesAt N (depth o) o.vertices (route N (depth o) o.vertices).1 : ℝ) ≤ accessBound N r := by
  have he : o.vertices.length = n := by
    rw [← List.toFinset_card_of_nodup o.nodup, o.covers, Finset.card_univ, Fintype.card_fin]
  have hp := totalPrice N o r 2 le_rfl hr h
  rw [Fintype.card_fin] at hp
  refine (probes_le N r _ _ h).trans ?_
  have hd : depth o = height n := by rw [depth, he]; rfl
  rw [he, hd]
  rw [hd] at hp
  exact mul_le_mul_of_nonneg_left (add_le_add hp le_rfl) (by unfold rate; positivity)

/-- Tables indexed by preorder allocation offsets. Reserve address zero
for null and one slot per event, including events without allocations. -/
def addressBits (N : Input n) := Nat.clog 2 (Route.allowance N + 1)

theorem addresses (N : Input n) (o : Order (Fin n)) (i : ℕ)
    (h : i ≤ (route N (depth o) o.vertices).2) : i < 2 ^ addressBits N :=
  (Nat.lt_succ_of_le (h.trans (order_cost N o))).trans_le (Nat.le_pow_clog (by decide) _)

/-- Count bits in a fixed-width trace of dictionary events. A record
contains two tags, a key and three addresses. A probe also reserves one
full-adder column. This excludes control and the rest of the computation. -/
def recordBits (N : Input n) := 2 + height n + 3 * addressBits N

def traceSize (N : Input n) (o : Order (Fin n)) :=
  let a := route N (depth o) o.vertices
  a.2 * recordBits N + probesAt N (depth o) o.vertices a.1 * (recordBits N + 1)

theorem trace_le (N : Input n) (o : Order (Fin n)) (r : ℕ)
    (hr : 1 ≤ r) (h : bounded (host N) r (depth o) o.vertices) :
    (traceSize N o : ℝ) ≤ (Route.allowance N : ℝ) * recordBits N +
      accessBound N r * (recordBits N + 1 : ℝ) := by
  unfold traceSize
  dsimp only
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (order_cost N o)) (by positivity))
    (mul_le_mul_of_nonneg_right (order_access N o r hr h) (by positivity))

def result (o : Order (Fin n)) (N : Input n) (R W : ℕ)
    (ks : List (Weights (Fin n))) (u v : Fin n → ℤ) : ℤ :=
  let t := (route N (depth o) o.vertices).1
  reconstruct _ (common_pos N (depth o) o.vertices) ((Fintype.card (Fin n) * W)^roles ks) fun p =>
    if h : p.Prime then
      letI : Fact p.Prime := ⟨h⟩
      let a := materialize (ZMod p) N (depth o) o.vertices t
      count R true (ks.map (liftPath (ZMod p))) (fun i => (u i : ZMod p))
        (fun i => (v i : ZMod p)) (depth o) o.vertices (stored o a)
    else 0

theorem result_eq (o : Order (Fin n)) (N : Input n) (R W : ℕ)
    (ks : List (Weights (Fin n))) (u v : Fin n → ℤ) :
    result o N R W ks u v = exactRun o N R W ks u v := by
  simp only [result, exactRun, exactOn, fieldOn, materialize_eq]

theorem routed_total (o : Order (Fin n)) (N : Input n) (R W : ℕ)
    (ks : List (Weights (Fin n))) (u v : Fin n → ℤ)
    (hu : ∀ i, |u i| ≤ (W:ℤ)) (hv : ∀ i, |v i| ≤ (W:ℤ))
    (hz : ∀ ws ∈ ks, ∀ z ∈ ws, ∀ i, |z i| ≤ (W:ℤ)) :
    result o N R W ks u v = total N ks u v ∧
    (route N (depth o) o.vertices).2 ≤ Route.allowance N :=
  ⟨(result_eq _ _ _ _ _ _ _).trans (exactRun_eq _ _ _ _ _ _ _ hu hv hz), order_cost _ _⟩

end DyadicRank.Route
