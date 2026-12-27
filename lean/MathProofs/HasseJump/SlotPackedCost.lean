import MathProofs.HasseJump.SlotPackedQuery
import MathProofs.HasseJump.SlotWeightsCost
import MathProofs.HasseJump.SlotPacketCost

/-! # Machine bound through extraction of every slot-conditioned count -/
namespace HasseJump.Clique.Slots.Packed
open Binary (Word)
open CountWord HasseTreedepth Param
open Packets (extent)

section Cost
variable {M : CostModel} {A : Type} [Code A] {K R U V L : A → ℕ}

theorem pts_atBase {W : A → List Word} (k : PTS M K) (m : PTS M R) (w : PTS M W) :
    PTS M fun a => atBase (K a) (R a) (W a) := by
  unfold atBase
  refine pts_total k (PTS.length' w) ?_
  have base := pts_up (β := ℕ) (pts_baseWord k m)
  have pow : PTS M fun q : A × ℕ =>
      CountWord.product (K q.1) q.2 fun _ => baseWord (K q.1) (R q.1) :=
    pts_product (F := fun (q : A × ℕ) _ => baseWord (K q.1) (R q.1)) (pts_up k) PTS.snd (pts_up base)
  exact pts_times (pts_up k) (PTS.getD' (pts_up w) PTS.snd []) pow

private theorem pts_combine {F : A → ℕ → Word} (k : PTS M K) (m : PTS M R) (u : PTS M U)
    (top : Bool) (f : PTS M fun q : A × ℕ => F q.1 q.2) :
    PTS M fun a => combine (K a) (R a) (U a) top (F a) := by
  unfold combine
  refine pts_total k (u.add (PTS.const 1)) ?_
  exact pts_times (pts_up k)
    (pts_weightWord (pts_up k) (pts_up m) (pts_up u) PTS.snd top) f

theorem pts_numerator {X : A → Packets.Data} (k : PTS M K) (m : PTS M R)
    (u : PTS M U) (v : PTS M V) (x : PTS M X) :
    PTS M fun a => numerator (K a) (R a) (U a) (V a) (X a) := by
  unfold numerator
  refine pts_combine k m u true ?_
  refine pts_combine (pts_up k) (pts_up m) (pts_up v) false ?_
  have row : PTS M fun q : A × ℕ => (X q.1).getD q.2 [] :=
    PTS.getD' (pts_up x) PTS.snd []
  exact pts_atBase (pts_up (pts_up k)) (pts_up (pts_up m)) (PTS.getD' (pts_up row) PTS.snd [])

theorem pts_extractWord {X : A → Packets.Data} (l : PTS M L) (m : PTS M R)
    (u : PTS M U) (v : PTS M V) (x : PTS M X) :
    PTS M fun a => extractWord (L a) (R a) (U a) (V a) (X a) := by
  have r := u.add (PTS.const 1)
  have s := v.add (PTS.const 1)
  have room : PTS M fun a => allowance (R a) (U a) (V a) :=
    ((PTS.const 2).mul ((r.mul r).add (s.mul s))).mul ((m.add (u.add v)).add (PTS.const 1))
  have k := (l.add room).add (PTS.const 1)
  exact pts_quotient l (pts_times k (pts_divisor k m u) (pts_divisor k m v))
    (pts_numerator k m u v x)

theorem pts_packed : PTS M packed := by
  have n : PTS M fun q : Job => q.1 := PTS.fst
  have m := ((PTS.const 2).mul n).add (PTS.const 1)
  exact pts_extractWord ((n.add (PTS.const 1)).mul m) m PTS.snd.fst' PTS.snd.snd'.fst'
    (PTS.snd.snd'.snd'.comp Packets.pts_run)

theorem pts_histogram : PTS M histogram := by
  have n : PTS M fun q : Job => q.1 := PTS.fst
  have m := ((PTS.const 2).mul n).add (PTS.const 1)
  exact PTS.map₂ (F := fun (q : Job) j => block (2*q.1+1) j (packed q)) (PTS.range' (n.add (PTS.const 1)))
    (pts_block (pts_up m) PTS.snd (pts_up pts_packed))

end Cost

open scoped Classical
noncomputable section

theorem prepare_size :
    ∃ C e : ℕ, ∀ {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
      (t : Term V K) (p : Request V),
      csize (prepare t p) ≤ C * (extent (Fintype.card V) (Fintype.card K) t.nodes + 1)^e := by
  obtain ⟨c,d,h⟩ := Packets.grid_size
  have idp : PolyIn (fun i : ℕ => i) id := PolyIn.self
  have inner : PolyIn (fun i : ℕ => c * (i+1)^d) id := ⟨c,d,fun _ => le_rfl⟩
  obtain ⟨C,e,bound⟩ := (inner.add ((PolyIn.const 3).mul idp)).add (PolyIn.const 7)
  refine ⟨C,e,?_⟩
  intro V K _ _ _ _ t p
  let s := extent (Fintype.card V) (Fintype.card K) t.nodes
  have n : 2*Fintype.card V+1 ≤ s := Nat.le_add_right _ _
  have len (b : Bool) : (marks p b).card ≤ s := by
    have h := Finset.card_le_univ (marks p b)
    rw [Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] at h
    omega
  refine le_trans ?_ (bound s)
  change csize (prepare t p) ≤ c * (s+1)^d + 3*s + 7
  unfold prepare
  split
  · rename_i dis
    have hg : csize (Packets.grid t p) ≤ c * (s+1)^d := h t p dis
    simp only [csize_prod,csize_nat]
    have left := len false
    have right := len true
    omega
  · simp only [csize_prod,csize_nat,csize_nil]
    omega

theorem histogram_time (M : CostModel) :
    ∃ (τ : Job → ℕ) (C e : ℕ), M.Runs histogram τ ∧
      ∀ {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Fintype K]
        (t : Term V K) (p : Request V),
        τ (prepare t p) ≤ C * (extent (Fintype.card V) (Fintype.card K) t.nodes + 1)^e := by
  obtain ⟨τ,exec,c,d,time⟩ := (pts_histogram (M := M)).1
  obtain ⟨a,b,size⟩ := prepare_size
  have outer : PolyIn (fun i : ℕ => c * (i+1)^d) id := ⟨c,d,fun _ => le_rfl⟩
  have inner : PolyIn (fun i : ℕ => a * (i+1)^b) id := ⟨a,b,fun _ => le_rfl⟩
  obtain ⟨C,e,h⟩ := PolyIn.comp (f := fun i : ℕ => a * (i+1)^b) outer inner
  refine ⟨τ,C,e,exec,?_⟩
  intro V K _ _ _ _ t p
  exact (time (prepare t p)).trans ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left
    (Nat.succ_le_succ (size t p)) d)).trans
    (h (extent (Fintype.card V) (Fintype.card K) t.nodes)))

end
end HasseJump.Clique.Slots.Packed
