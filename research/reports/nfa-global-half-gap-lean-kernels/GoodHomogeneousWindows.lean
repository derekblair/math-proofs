import BufferedWindows
import AcceptingCrossingCharge
import BadHypergraph

namespace GoodHomogeneousWindows

open BufferedWindows AcceptingCrossingCharge GlobalGapWords

variable {Q Alphabet M : Type*}
    [Fintype Q] [DecidableEq Q] [Monoid M] [Fintype M]

/-- Combine the actual accepting-run charge, exact hyperedge avoidance,
and ordered Ramsey selection on the true subwords between marks. -/
theorem select (A : Alphabet → Matrix Q Q ℕ) (hBool : ∀ a s t, A a s t ≤ 1)
    (I F : Finset Q) (w : List Alphabet) (tag : List Alphabet → M)
    (k h d : ℕ) (marks : Fin k → Mark tag w) (pool : Finset (Fin k))
    (ord : ∀ i j, i < j → (marks i).right ≤ (marks j).left)
    (hdt : d ≤ RamseyPairs.bound (Fintype.card M) h)
    (ht : RamseyPairs.bound (Fintype.card M) h ≤ pool.card)
    (hbudget : score A I F w * (Fintype.card Q-1).choose d *
      (RamseyPairs.bound (Fintype.card M) h).choose d < pool.card.choose d) :
    ∃ (selected : Fin h ↪o Fin k) (V : M),
      (∀ i, selected i ∈ pool) ∧
      (∀ i j : Fin h, i < j →
        tag (slice w (marks (selected i)).stop (marks (selected j)).start) = V) ∧
      ∀ p : Accepted A I F w,
        ((Finset.univ.map selected.toEmbedding) ∩ crossed pool
          (fun i => ⟨(marks i).start, Nat.lt_succ_of_le
            ((marks i).nonempty.le.trans ((marks i).right_lt.le.trans (marks i).end_le))⟩)
          (fun i => ⟨(marks i).stop, Nat.lt_succ_of_le
            ((marks i).right_lt.le.trans (marks i).end_le)⟩) p).card < d := by
  classical
  let a : Fin k → Fin (w.length+1) := fun i => ⟨(marks i).start,
    Nat.lt_succ_of_le ((marks i).nonempty.le.trans ((marks i).right_lt.le.trans (marks i).end_le))⟩
  let b : Fin k → Fin (w.length+1) := fun i => ⟨(marks i).stop,
    Nat.lt_succ_of_le ((marks i).right_lt.le.trans (marks i).end_le)⟩
  let runPool : Finset (Accepted A I F w) := Finset.univ
  let bad := CrossingCharge.badSets runPool (crossed pool a b) d
  have hforward : ∀ i ∈ pool, a i ≤ b i := fun i _ => (marks i).nonempty.le
  have hdisj : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → b i ≤ a j ∨ b j ≤ a i := by
    intro i _ j _ hne
    have h' {x y : Fin k} (hxy : x < y) : b x ≤ a y :=
      (marks x).right_lt.le.trans ((ord x y hxy).trans (marks y).left_lt.le)
    exact (lt_or_gt_of_ne hne).elim (fun hij => Or.inl (h' hij)) (fun hji => Or.inr (h' hji))
  have hbad : ∀ e ∈ bad, e ⊆ pool ∧ e.card = d :=
    CrossingCharge.badSets_subset_pool runPool (crossed pool a b) pool d
      (fun p _ => Finset.filter_subset _ _)
  have hc : bad.card ≤ score A I F w * (Fintype.card Q-1).choose d :=
    literal_bad_charge A hBool I F w d pool a b hforward hdisj
  have havg := (Nat.mul_le_mul_right
    ((RamseyPairs.bound (Fintype.card M) h).choose d) hc).trans_lt hbudget
  obtain ⟨avoid, has, hcard, havoid⟩ :=
    BadHypergraph.exists_avoiding pool bad d _ hdt ht hbad havg
  let c := fun i j : Fin k => tag (slice w (marks i).stop (marks j).start)
  obtain ⟨S, V, hsub, hmono⟩ :=
    RamseyPairs.exists_ordered_embedding_anyFinite c h avoid (by omega)
  have hav : ∀ p ∈ runPool, (avoid ∩ crossed pool a b p).card < d :=
    (CrossingCharge.avoids_badSets_iff runPool (crossed pool a b) d avoid).mp havoid
  refine ⟨S,V,fun i => has (hsub i),hmono,?_⟩
  intro p
  change ((Finset.univ.map S.toEmbedding) ∩ crossed pool a b p).card < d
  have hs : Finset.univ.map S.toEmbedding ⊆ avoid := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact hsub j
  have hsi : (Finset.univ.map S.toEmbedding ∩ crossed pool a b p) ⊆
      avoid ∩ crossed pool a b p := by
    intro i hi
    exact Finset.mem_inter.mpr ⟨hs (Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2⟩
  exact (Finset.card_le_card hsi).trans_lt (hav p (by simp [runPool]))

#print axioms select
end GoodHomogeneousWindows
