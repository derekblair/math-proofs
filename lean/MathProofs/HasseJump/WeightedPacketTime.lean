import MathProofs.HasseJump.WeightedPacketSize
import MathProofs.HasseJump.AnnotationProgramCost

/-! # Query time for a supplied signed optimum program

Column zero answers the prefix query. A single supplied packet serves
every step of either binary walk. The size bound does not charge the
construction of the packet, which inspects the signed input matrix.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open Binary (Word)
open Sparse.Circuit (Packet ask index)
open HasseTreedepth Param
open Frontier.Transfer (listBudget)

variable {M : CostModel}

theorem pts_prefix : PTS M fun x : Packet × Word => ask x.1 0 x.2 := by
  have q : PTS M fun x : Packet × Word => (x.1,(0 : ℕ),x.2) :=
    PTS.fst.pair ((PTS.const 0).pair PTS.snd)
  exact q.comp Sparse.Circuit.pts_ask

theorem pts_index : PTS M fun x : Packet × Bool × Word => index x.1 0 x.2.1 x.2.2 := by
  have q : PTS M fun x : Packet × Bool × Word => (x.1,(0 : ℕ),x.2) :=
    PTS.fst.pair ((PTS.const 0).pair PTS.snd)
  exact q.comp Sparse.Circuit.pts_index

variable {A B : Type} [Code A] [Code B]

def After (M : CostModel) (f : Packet × A → B) : Prop :=
  ∃ (τ : Packet × A → ℕ) (C e : ℕ), M.Runs f τ ∧
    ∀ {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K]
      (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K), (∀ i, i ∈ ks) → ∀ x : A,
      τ (prepare xs ks w t,x) ≤ C * (budget (Fintype.card K) (Fintype.card V) t.nodes ks.length +
        csize x + 2)^e

theorem after_packet {f : Packet × A → B} (h : PTS M f) : After M f := by
  obtain ⟨τ,run,C,e,le⟩ := h.1
  refine ⟨τ,C,e,run,?_⟩
  intro V K _ _ _ _ xs ks w t all x
  refine (le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  rw [csize_prod]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add_right (packet_size xs w t all) _))

theorem prefix_time (M : CostModel) :
    After M (fun x : Packet × Word => ask x.1 0 x.2) :=
  after_packet pts_prefix

theorem index_time (M : CostModel) :
    After M (fun x : Packet × Bool × Word => index x.1 0 x.2.1 x.2.2) :=
  after_packet pts_index

private theorem list_poly {X : Type} {n d σ : X → ℕ} (hn : PolyIn n σ) (hd : PolyIn d σ) :
    PolyIn (fun x => listBudget (n x) (d x)) σ :=
  ((hn.mul hd).add hn).add (PolyIn.const 1)

theorem budget_poly (k : ℕ) {X : Type} {n s b σ : X → ℕ}
    (hn : PolyIn n σ) (hs : PolyIn s σ) (hb : PolyIn b σ) :
    PolyIn (fun x => budget k (n x) (s x) (b x)) σ := by
  have power : PolyIn (fun i : ℕ => (i+1)^(k*2)) (fun i => i) :=
    ⟨1,k*2,fun _ => by simp⟩
  have rows := (PolyIn.const (Sparse.reportSize k)).mul (PolyIn.comp (f := n) power hn)
  have z := ((PolyIn.const 4).add (rows.add (PolyIn.const 1))).add (PolyIn.const (2^(k*k)))
  have m := (z.mul z).mul (PolyIn.const (2^(k*k) * 2^(k*k)))
  have l := ((PolyIn.const 2).mul m).mul ((PolyIn.const 6).mul hs)
  have d := hs.mul ((((PolyIn.const 2).mul hb).mul hb).add (PolyIn.const 2))
  have mask := list_poly d (PolyIn.const 5)
  have prog := list_poly l (list_poly m ((mask.add ((PolyIn.const 2).mul l)).add (PolyIn.const 6)))
  have root := list_poly z (l.add (PolyIn.const 7))
  exact ((d.add (PolyIn.const 1)).add ((prog.add root).add (PolyIn.const 1))).add (PolyIn.const 1)

/-- One machine serves all palettes. The polynomial for the numerical
query can depend on the palette cardinality, including its degree. -/
theorem After.fixed_palette {f : Packet × A → B} (h : After M f) :
    ∃ τ, M.Runs f τ ∧ ∀ k : ℕ, ∃ C e : ℕ,
      ∀ {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K] [Fintype K],
        Fintype.card K = k → ∀ (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K),
        (∀ i, i ∈ ks) → ∀ x : A, τ (prepare xs ks w t,x) ≤
          C * (Fintype.card V + t.nodes + ks.length + csize x + 1)^e := by
  obtain ⟨τ,c,r,run,time⟩ := h
  refine ⟨τ,run,fun k => ?_⟩
  let size : ℕ × ℕ × ℕ × ℕ → ℕ := fun y => y.1 + y.2.1 + y.2.2.1 + y.2.2.2
  have whole : PolyIn size size := PolyIn.self
  have n : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ => y.1) size :=
    whole.mono fun y => by dsimp [size]; omega
  have s : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ => y.2.1) size :=
    whole.mono fun y => by dsimp [size]; omega
  have b : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ => y.2.2.1) size :=
    whole.mono fun y => by dsimp [size]; omega
  have a : PolyIn (fun y : ℕ × ℕ × ℕ × ℕ => y.2.2.2) size :=
    whole.mono fun y => by dsimp [size]; omega
  have inner := ((budget_poly k n s b).add a).add (PolyIn.const 1)
  have outer : PolyIn (fun i : ℕ => c * (i+1)^r) (fun i => i) := ⟨c,r,fun _ => le_rfl⟩
  obtain ⟨C,e,bound⟩ := PolyIn.comp (f := fun y : ℕ × ℕ × ℕ × ℕ =>
    budget k y.1 y.2.1 y.2.2.1 + y.2.2.2 + 1) outer inner
  refine ⟨C,e,?_⟩
  intro V K _ _ _ _ hk xs ks w t all x
  have le := time xs ks w t all x
  rw [hk] at le
  exact le.trans (bound (Fintype.card V,t.nodes,ks.length,csize x))

end HasseJump.Clique.Verifier.Weighted.Ties
