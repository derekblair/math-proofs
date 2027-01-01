import MathProofs.HasseJump.AnnotationPacketSize
import MathProofs.HasseJump.AnnotationOptimum

/-! # Time bounds for annotation queries after a single preparation

The machine and polynomial exponent are uniform. Neither the numerical
query nor the time for evaluating it uses an encoding of a colour record.
-/

namespace HasseJump.Clique.Verifier.Sparse.Circuit
open Binary (Word)
open HasseTreedepth Param

variable {M : CostModel} {A B : Type} [Code A] [Code B]

def After (M : CostModel) (f : Packet × A → B) : Prop :=
  ∃ (τ : Packet × A → ℕ) (C e : ℕ), M.Runs f τ ∧
    ∀ {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
      (ks : List K) (t : Term V K), (∀ i, i ∈ ks) → t.Valid → ∀ x : A,
      τ (prepare ks t,x) ≤ C * (budget (Fintype.card K) (Fintype.card V) t.nodes ks.length +
        csize x + 2)^e

theorem after_packet {f : Packet × A → B} (h : PTS M f) : After M f := by
  obtain ⟨τ,run,C,e,le⟩ := h.1
  refine ⟨τ,C,e,run,?_⟩
  intro V K _ _ _ _ ks t all valid x
  refine (le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  rw [csize_prod]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_right (packet_size all valid) _))

theorem columns_time (M : CostModel) :
    After M (fun x : Packet × Word × List ℕ => columns x.1 x.2.1 x.2.2) :=
  after_packet pts_columns

theorem report_time (M : CostModel) :
    After M (fun x : Packet × ℕ => report x.1 x.2) :=
  after_packet pts_report

theorem index_time (M : CostModel) :
    After M (fun x : Request => index x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  after_packet pts_index

/-- If the caller can generate the packet, the generator is charged
once, even when the consumer is the entire binary walk. Both
the vertex type and the palette may vary with the coded input. -/
theorem After.compose {f : Packet × A → B} (h : After M f) {X : Type} [Code X]
    {V K : X → Type} [∀ x, DecidableEq (V x)] [∀ x, Fintype (V x)]
    [∀ x, DecidableEq (K x)] [∀ x, Fintype (K x)]
    (ks : (x : X) → List (K x)) (t : (x : X) → Term (V x) (K x)) (all : ∀ x i, i ∈ ks x)
    (valid : ∀ x, (t x).Valid) {τ : X → ℕ}
    (gen : M.Runs (fun x => prepare (ks x) (t x)) τ) {arg : X → A} {u : X → ℕ}
    (read : M.Runs arg u) :
    ∃ C e : ℕ, M.Runs (fun x => f (prepare (ks x) (t x),arg x))
      (fun x => τ x + u x + C * (budget (Fintype.card (K x)) (Fintype.card (V x))
        (t x).nodes (ks x).length + csize (arg x) + 2)^e) := by
  obtain ⟨_,C,e,run,le⟩ := h
  exact ⟨C,e,M.mono (M.comp (M.pair gen read) run) fun x =>
    Nat.add_le_add_left (le (ks x) (t x) (all x) (valid x) (arg x)) _⟩

end HasseJump.Clique.Verifier.Sparse.Circuit
