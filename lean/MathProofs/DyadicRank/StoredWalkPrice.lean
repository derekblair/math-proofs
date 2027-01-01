import MathProofs.DyadicRank.StoredWalkPins

/-! Count actual literals and operations of the packed program.
Include the fresh zero and every signed affine term, even when its
coefficient vanishes. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit
variable {K : Type}

theorem initial_counts (v : ℕ → K) (k : ℕ) :
    Stream.forward (initial v k) = 2*k ∧ Stream.records (initial v k) = [] := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [initial, Stream.forward, Stream.records, ih.1, ih.2, and_true]
    omega

theorem body_counts {p n : ℕ} (q : ℕ) (w : Site p n → ℤ) (t : Code) :
    Stream.forward (translate q w t) = 2 * slots p n + 8 * t.length ∧
      (Stream.records (translate q w t)).length = t.length := by
  induction t with
  | nil =>
    simp only [translate, seedFile, (initial_counts _ _).1, (initial_counts _ _).2,
      List.length_nil, Nat.mul_zero, Nat.add_zero, and_self]
  | cons g t ih =>
    simp only [translate, Stream.forward, Stream.records, ih.1, List.length_cons, ih.2]
    exact ⟨by omega, trivial⟩

theorem total_counts {q : ℕ} (t : Stream.Code (ZMod q)) (src : List ℕ → ℕ)
    (ws : List (List ℕ)) :
    let u := (Stream.total t src ws).code
    Stream.forward u = Stream.forward t + 2 + 8 * ws.length ∧
      (Stream.records u).length = (Stream.records t).length + ws.length := by
  induction ws with
  | nil => simp [Stream.total, Stream.forward, Stream.records, Nat.add_comm]
  | cons a ws ih =>
    obtain ⟨hf,hr⟩ := ih
    simp only [Stream.total, Stream.addTerm, Stream.forward, Stream.records,
      hf, List.length_cons, hr]
    omega

variable (s : Shape) (N : Graph s.n) (z : Pattern.Weight s.p s.n)

def program (q : ℕ) := (s.program (plan s N z (order s.p s.n)) q).code
def gatesIssued := (compile s.p N (partitions s.p)).code.length + (partitions s.p).length

theorem program_counts (q : ℕ) :
    let t := program s N z q
    Stream.forward t = 2*((s.p+2)*s.n+3) + 8*gatesIssued s N ∧
      (Stream.records t).length = gatesIssued s N := by
  dsimp only [program, Shape.program, plan, gatesIssued]
  obtain ⟨hf,hr⟩ := body_counts q (weights z) (compile s.p N (partitions s.p)).code
  obtain ⟨hf',hr'⟩ := total_counts (translate q (weights z) (compile s.p N (partitions s.p)).code)
    (source (compile s.p N (partitions s.p))) (partitions s.p)
  unfold slots at hf
  exact ⟨by omega, by omega⟩

theorem price_eq (q : ℕ) :
    let t := program s N z q
    Stream.price t = 2*((s.p+2)*s.n+3) + 1 + 23*gatesIssued s N +
      2 * products (Stream.records t) := by
  obtain ⟨hf,hr⟩ := program_counts s N z q
  dsimp only
  rw [Stream.price, reverseAccesses_eq, hf, hr]
  omega

def service (q : ℕ) :=
  Stream.price (program s N z q) + 2 + 2*((s.p+2)*s.n) +
    totalOn (partitions s.p) (fun a => visits N (decode s.p a).length)

theorem service_le (q : ℕ) :
    service s N z q ≤ charge s.p N (partitions s.p) := by
  have h := Heap.products_le (Stream.records (program s N z q))
  rw [(program_counts s N z q).2] at h
  rw [service, price_eq]
  dsimp only [charge]
  unfold gatesIssued at h ⊢
  omega

end DyadicRank.StoredWalk
